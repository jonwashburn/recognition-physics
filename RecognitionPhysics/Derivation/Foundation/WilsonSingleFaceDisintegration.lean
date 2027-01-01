import RecognitionPhysics.Derivation.Foundation.WilsonGaussianCompletion
import RecognitionPhysics.Derivation.Foundation.WilsonNativeConditionalDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace RecognitionPhysics.Derivation.Foundation.WilsonSingleFaceDisintegration

open MeasureTheory Filter
open scoped BigOperators Topology
open WilsonFiniteCharacterExpansion WilsonFourierCompletion
open WilsonGaussianCompletion
open WilsonNativeConditionalDensity WilsonCompletionReferenceLaw
noncomputable section

variable {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]

def adjoinColumn (A : P → E → ℤ) (column : E → ℤ) : Option P → E → ℤ
  | none => column
  | some p => A p

def adjoinCoefficients (c : P → ℤ → ℂ) (d : ℤ → ℂ) : Option P → ℤ → ℂ
  | none => d
  | some p => c p

def columnFlux (column : E → ℤ) (x : E → Phase) : Phase :=
  ∑ e, column e • x e

theorem boundaryCharacter_neg_mul_eq_fourier_columnFlux
    (column : E → ℤ) (n : ℤ) (x : E → Phase) :
    boundaryCharacter (fun e => -(n * column e)) x =
      fourier n (columnFlux column x) := by
  have h := incidence_characters (P := Unit) (E := E)
    (fun _ : Unit => column) (fun _ : Unit => n) x
  simpa [boundaryCharacter, columnFlux, charge, flux] using h.symm

theorem adjoined_zero_integrand_eq
    (A : P → E → ℤ) (column : E → ℤ)
    (c : P → ℤ → ℂ) (d : ℤ → ℂ) (x : E → Phase) :
    (∏ q : Option P,
      seriesKernel (adjoinCoefficients c d q)
        (flux (adjoinColumn A column) x q)) * boundaryCharacter 0 x =
      seriesKernel d (columnFlux column x) *
        (∏ p, seriesKernel (c p) (flux A x p)) := by
  simp [adjoinCoefficients, adjoinColumn, columnFlux, Fintype.prod_option,
    boundaryCharacter, flux]

theorem adjoined_zero_completion_eq_integral
    (A : P → E → ℤ) (column : E → ℤ)
    (c : P → ℤ → ℂ) (d : ℤ → ℂ) :
    completion (adjoinColumn A column) (adjoinCoefficients c d) 0 =
      ∫ x : E → Phase, seriesKernel d (columnFlux column x) *
        (∏ p, seriesKernel (c p) (flux A x p)) ∂linkHaar := by
  unfold completion
  apply integral_congr_ae
  exact ae_of_all _ (fun x => adjoined_zero_integrand_eq A column c d x)

private lemma columnFlux_eq_flux_unit
    (column : E → ℤ) (x : E → Phase) :
    columnFlux column x = flux (fun _ : Unit => column) x () := by
  rfl

private lemma seriesKernel_integrable
    (A : P → E → ℤ) (c : P → ℤ → ℂ)
    (hc : ∀ p, Summable (fun n : ℤ => ‖c p n‖)) :
    Integrable
      (fun x : E → Phase => ∏ p, seriesKernel (c p) (flux A x p)) linkHaar := by
  have hsum (p : P) (x : E → Phase) :
      Summable (fun n : ℤ => c p n * fourier n (flux A x p)) := by
    apply (hc p).of_norm_bounded
    intro n
    rw [norm_mul, show ‖fourier n (flux A x p)‖ = 1
      from Circle.norm_coe _, mul_one]
  have hbound (p : P) (x : E → Phase) :
      ‖seriesKernel (c p) (flux A x p)‖ ≤ ∑' n : ℤ, ‖c p n‖ := by
    have hsum_norm : Summable (fun n : ℤ =>
        ‖c p n * fourier n (flux A x p)‖) := by
      simpa only [norm_mul, show ∀ n : ℤ, ‖fourier n (flux A x p)‖ = 1
        from fun n => Circle.norm_coe _, mul_one] using hc p
    calc
      ‖seriesKernel (c p) (flux A x p)‖ ≤
          ∑' n : ℤ, ‖c p n * fourier n (flux A x p)‖ :=
        norm_tsum_le_tsum_norm hsum_norm
      _ = ∑' n : ℤ, ‖c p n‖ := by
        apply tsum_congr
        intro n
        rw [norm_mul, show ‖fourier n (flux A x p)‖ = 1
          from Circle.norm_coe _, mul_one]
  let partialSum := fun (s : Finset ℤ) (x : E → Phase) =>
    ∏ p, ∑ n ∈ s, c p n * fourier n (flux A x p)
  have hpartial_meas (s : Finset ℤ) :
      AEStronglyMeasurable (partialSum s) linkHaar := by
    have hcont : Continuous (fun x : E → Phase =>
        ∏ p, ∑ n ∈ s, c p n * fourier n (flux A x p)) := by
      fun_prop
    exact hcont.aestronglyMeasurable
  have hpartial_lim : ∀ᵐ x : E → Phase ∂linkHaar,
      Tendsto (fun s : Finset ℤ => partialSum s x) atTop
        (𝓝 (∏ p, seriesKernel (c p) (flux A x p))) := by
    exact ae_of_all _ (fun x =>
      tendsto_finset_prod _ (fun p _ =>
        (hsum p x).hasSum))
  have hmeas : AEStronglyMeasurable
      (fun x : E → Phase => ∏ p, seriesKernel (c p) (flux A x p)) linkHaar :=
    aestronglyMeasurable_of_tendsto_ae atTop hpartial_meas hpartial_lim
  refine (integrable_const (∏ p, ∑' n : ℤ, ‖c p n‖)).mono' hmeas ?_
  exact ae_of_all _ (fun x => by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun p _ => hbound p x))

private lemma charged_term_integrable
    (A : P → E → ℤ) (column : E → ℤ)
    (c : P → ℤ → ℂ) (d : ℤ → ℂ)
    (hc : ∀ p, Summable (fun n : ℤ => ‖c p n‖)) (n : ℤ) :
    Integrable
      (fun x : E → Phase =>
        (d n * fourier n (columnFlux column x)) *
          (∏ p, seriesKernel (c p) (flux A x p))) linkHaar := by
  have hcolumn : Continuous (columnFlux column) := by
    simpa [columnFlux] using
      (continuous_flux (A := fun _ : Unit => column) ())
  apply (seriesKernel_integrable A c hc).bdd_mul
  · exact (continuous_const.mul ((fourier n).continuous.comp hcolumn)).aestronglyMeasurable
  · exact ae_of_all _ (fun x => by
      rw [norm_mul, show ‖fourier n (columnFlux column x)‖ = 1
        from Circle.norm_coe _, mul_one])

private lemma charged_terms_integral_norm_summable
    (A : P → E → ℤ) (column : E → ℤ)
    (c : P → ℤ → ℂ) (d : ℤ → ℂ)
    (hc : ∀ p, Summable (fun n : ℤ => ‖c p n‖))
    (hd : Summable (fun n : ℤ => ‖d n‖)) :
    Summable (fun n : ℤ =>
      ∫ x : E → Phase,
        ‖(d n * fourier n (columnFlux column x)) *
          (∏ p, seriesKernel (c p) (flux A x p))‖ ∂linkHaar) := by
  let g : (E → Phase) → ℂ := fun x => ∏ p, seriesKernel (c p) (flux A x p)
  have hg : Integrable g linkHaar := seriesKernel_integrable A c hc
  let M : ℝ := ∫ x : E → Phase, ‖g x‖ ∂linkHaar
  have hterm (n : ℤ) :
      (∫ x : E → Phase,
        ‖(d n * fourier n (columnFlux column x)) * g x‖ ∂linkHaar) =
        ‖d n‖ * M := by
    calc
      _ = ∫ x : E → Phase, ‖d n‖ * ‖g x‖ ∂linkHaar := by
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by
          change ‖(d n * fourier n (columnFlux column x)) * g x‖ =
            ‖d n‖ * ‖g x‖
          rw [norm_mul, norm_mul,
            show ‖fourier n (columnFlux column x)‖ = 1
              from Circle.norm_coe _, mul_one])
      _ = ‖d n‖ * M := by
        rw [integral_const_mul]
  dsimp [g] at hterm
  apply (hd.mul_right M).congr
  intro n
  exact (hterm n).symm

theorem adjoined_zero_completion_eq_tsum
    (A : P → E → ℤ) (column : E → ℤ)
    (c : P → ℤ → ℂ) (d : ℤ → ℂ)
    (hd : Summable (fun n : ℤ => ‖d n‖))
    (hF_int : ∀ n : ℤ, Integrable
      (fun x : E → Phase =>
        (d n * fourier n (columnFlux column x)) *
          (∏ p, seriesKernel (c p) (flux A x p))) linkHaar)
    (hF_sum : Summable (fun n : ℤ =>
      ∫ x : E → Phase,
        ‖(d n * fourier n (columnFlux column x)) *
          (∏ p, seriesKernel (c p) (flux A x p))‖ ∂linkHaar)) :
    completion (adjoinColumn A column) (adjoinCoefficients c d) 0 =
      ∑' n : ℤ, d n *
        completion A c (fun e => -(n * column e)) := by
  have hpoint (x : E → Phase) :
      (∑' n : ℤ,
        (d n * fourier n (columnFlux column x)) *
          (∏ p, seriesKernel (c p) (flux A x p))) =
        seriesKernel d (columnFlux column x) *
          (∏ p, seriesKernel (c p) (flux A x p)) := by
    have hs : Summable (fun n : ℤ => d n * fourier n (columnFlux column x)) := by
      apply hd.of_norm_bounded
      intro n
      rw [norm_mul, show ‖fourier n (columnFlux column x)‖ = 1
        from Circle.norm_coe _, mul_one]
    exact (hs.hasSum.mul_right _).tsum_eq
  have hterm (n : ℤ) :
      (∫ x : E → Phase,
        (d n * fourier n (columnFlux column x)) *
          (∏ p, seriesKernel (c p) (flux A x p)) ∂linkHaar) =
        d n * completion A c (fun e => -(n * column e)) := by
    calc
      _ = d n * (∫ x : E → Phase,
          fourier n (columnFlux column x) *
            (∏ p, seriesKernel (c p) (flux A x p)) ∂linkHaar) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _ = d n * completion A c (fun e => -(n * column e)) := by
        congr 1
        unfold completion
        apply integral_congr_ae
        exact ae_of_all _ (fun x => by
          change fourier n (columnFlux column x) *
              (∏ p, seriesKernel (c p) (flux A x p)) =
            (∏ p, seriesKernel (c p) (flux A x p)) *
              boundaryCharacter (fun e => -(n * column e)) x
          rw [boundaryCharacter_neg_mul_eq_fourier_columnFlux]
          ring)
  calc
    completion (adjoinColumn A column) (adjoinCoefficients c d) 0 =
        ∫ x : E → Phase, ∑' n : ℤ,
          (d n * fourier n (columnFlux column x)) *
            (∏ p, seriesKernel (c p) (flux A x p)) ∂linkHaar := by
      rw [adjoined_zero_completion_eq_integral]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => (hpoint x).symm)
    _ = ∑' n : ℤ, ∫ x : E → Phase,
        (d n * fourier n (columnFlux column x)) *
          (∏ p, seriesKernel (c p) (flux A x p)) ∂linkHaar :=
      (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
    _ = ∑' n : ℤ, d n *
        completion A c (fun e => -(n * column e)) := by
      apply tsum_congr
      exact hterm

theorem adjoined_zero_completion_eq_tsum_of_summable
    (A : P → E → ℤ) (column : E → ℤ)
    (c : P → ℤ → ℂ) (d : ℤ → ℂ)
    (hc : ∀ p, Summable (fun n : ℤ => ‖c p n‖))
    (hd : Summable (fun n : ℤ => ‖d n‖)) :
    completion (adjoinColumn A column) (adjoinCoefficients c d) 0 =
      ∑' n : ℤ, d n *
        completion A c (fun e => -(n * column e)) := by
  apply adjoined_zero_completion_eq_tsum A column c d hd
  · intro n
    exact charged_term_integrable A column c d hc n
  · exact charged_terms_integral_norm_summable A column c d hc hd

theorem gaussian_adjoined_zero_completion_eq_tsum
    (A : P → E → ℤ) (column : E → ℤ)
    (tout : P → ℝ) (t : ℝ)
    (ht : 0 < t) (htout : ∀ p, 0 < tout p) :
    completion (adjoinColumn A column)
        (adjoinCoefficients
          (fun p k => gaussianCoeffComplex (tout p) k)
          (fun n => gaussianCoeffComplex t n)) 0 =
      ∑' n : ℤ, gaussianCoeffComplex t n *
        completion A (fun p k => gaussianCoeffComplex (tout p) k)
          (fun e => -(n * column e)) := by
  apply adjoined_zero_completion_eq_tsum_of_summable A column
    (fun p k => gaussianCoeffComplex (tout p) k)
    (fun n => gaussianCoeffComplex t n)
  · intro p
    simpa only [gaussianCoeffComplex, Complex.norm_real, Real.norm_eq_abs] using
      (summable_gaussianCoeff (htout p))
  · simpa only [gaussianCoeffComplex, Complex.norm_real, Real.norm_eq_abs] using
      (summable_gaussianCoeff ht)

theorem gaussianCompletionWeight_eq_adjoined_div
    {Ω : Type*} [MeasurableSpace Ω]
    (A : P → E → ℤ) (tout : P → ℝ) (column : E → ℤ)
    (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (htout : ∀ p, 0 < tout p)
    (x : Ω) :
    gaussianCompletionWeight A tout column t x =
      (completion (adjoinColumn A column)
        (adjoinCoefficients
          (fun p k => gaussianCoeffComplex (tout p) k)
          (fun n => gaussianCoeffComplex (t x) n)) 0).re /
        (completion A (fun p k => gaussianCoeffComplex (tout p) k) 0).re := by
  let C0 : ℂ := completion A (fun p k => gaussianCoeffComplex (tout p) k) 0
  let Cn : ℤ → ℂ := fun n =>
    completion A (fun p k => gaussianCoeffComplex (tout p) k)
      (fun e => -(n * column e))
  have hC0 : 0 < C0.re := by
    dsimp [C0]
    exact lt_of_lt_of_le zero_lt_one
      (gaussian_completion_zero_re_ge_one A tout htout)
  have hCn_norm (n : ℤ) : ‖Cn n‖ ≤ C0.re := by
    dsimp [Cn, C0]
    exact gaussian_completion_norm_le_zero A tout htout
      (fun e => -(n * column e))
  have hCn_real (n : ℤ) : Cn n = (Cn n).re := by
    apply Complex.ext
    · rfl
    · simpa [Cn] using (gaussian_completion_nonnegative A tout htout
        (fun e => -(n * column e))).2
  have hsum : Summable (fun n : ℤ => gaussianCoeffComplex (t x) n * Cn n) := by
    have hgauss : Summable (fun n : ℤ => ‖gaussianCoeffComplex (t x) n‖) := by
      simpa only [gaussianCoeffComplex, Complex.norm_real, Real.norm_eq_abs] using
        (summable_gaussianCoeff (ht x))
    have hmajor : Summable (fun n : ℤ =>
        ‖gaussianCoeffComplex (t x) n‖ * C0.re) := hgauss.mul_right C0.re
    apply hmajor.of_norm_bounded
    intro n
    calc
      ‖gaussianCoeffComplex (t x) n * Cn n‖ =
          ‖gaussianCoeffComplex (t x) n‖ * ‖Cn n‖ := norm_mul _ _
      _ ≤ ‖gaussianCoeffComplex (t x) n‖ * C0.re :=
        mul_le_mul_of_nonneg_left (hCn_norm n) (norm_nonneg _)
  have hfull := gaussian_adjoined_zero_completion_eq_tsum A column tout (t x)
    (ht x) htout
  unfold gaussianCompletionWeight completionWeight exteriorCoeff
  change (∑' n : ℤ, (Cn n).re / C0.re * gaussianCoeff (t x) n) =
    (completion (adjoinColumn A column)
      (adjoinCoefficients
        (fun p k => gaussianCoeffComplex (tout p) k)
        (fun n => gaussianCoeffComplex (t x) n)) 0).re / C0.re
  rw [hfull, Complex.re_tsum hsum]
  rw [← tsum_div_const]
  apply tsum_congr
  intro n
  rw [hCn_real n]
  simp only [gaussianCoeffComplex, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, mul_zero, sub_zero]
  field_simp [hC0.ne']

end
end RecognitionPhysics.Derivation.Foundation.WilsonSingleFaceDisintegration
