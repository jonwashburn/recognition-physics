import RecognitionPhysics.Derivation.Foundation.WilsonGaussianPrecisionDisintegration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.Norm

namespace RecognitionPhysics.Derivation.Foundation.WilsonGaussianProductLaw

open MeasureTheory ProbabilityTheory Filter
open WilsonGaussianCompletion WilsonNativeConditionalDensity
open WilsonFiniteCharacterExpansion
open WilsonFourierCompletion WilsonCompletionReferenceLaw
open WilsonPrecisionConditionalDisintegration WilsonGaussianPrecisionDisintegration
open scoped BigOperators ENNReal Topology
noncomputable section

def gaussianLatticeTheta (t : ℝ) : ℝ :=
  ∑' n : ℤ, gaussianCoeff t n

def gaussianLatticeThetaPos (t : ℝ) : ℝ :=
  ∑' n : ℤ, if 0 < t then gaussianCoeff t n else 0

theorem gaussianLatticeTheta_eq_pos {t : ℝ} (ht : 0 < t) :
    gaussianLatticeThetaPos t = gaussianLatticeTheta t := by
  unfold gaussianLatticeThetaPos gaussianLatticeTheta
  apply tsum_congr
  intro n
  simp [ht]

theorem summable_gaussianLatticeTheta {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => gaussianCoeff t n) := by
  exact (summable_gaussianCoeff ht).congr
    (fun n => abs_of_nonneg (gaussianCoeff_nonneg n))

theorem gaussianLatticeTheta_nonneg (t : ℝ) : 0 ≤ gaussianLatticeThetaPos t := by
  unfold gaussianLatticeThetaPos
  exact tsum_nonneg (fun n => by
    split_ifs with h
    · exact gaussianCoeff_nonneg n
    · exact le_rfl)

theorem gaussianLatticeThetaPos_measurable :
    Measurable gaussianLatticeThetaPos := by
  have hm : ∀ n : ℤ, Measurable (fun t : ℝ =>
      if 0 < t then gaussianCoeff t n else 0) := by
    intro n
    apply Measurable.ite measurableSet_Ioi
    · unfold gaussianCoeff
      have harg : Measurable (fun x : ℝ => -x * (n : ℝ) ^ 2 / 2) := by
        fun_prop
      exact Real.continuous_exp.measurable.comp harg
    · exact measurable_const
  have he : ∀ t : ℝ, Summable (fun n : ℤ =>
      if 0 < t then gaussianCoeff t n else 0) := by
    intro t
    by_cases ht : 0 < t
    · simpa [ht] using summable_gaussianLatticeTheta ht
    · simpa [ht] using (summable_zero : Summable (fun _ : ℤ => (0 : ℝ)))
  have h := (Measurable.ennreal_tsum (fun n =>
      ((hm n).ennreal_ofReal))).ennreal_toReal
  convert h using 1
  funext t
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => by
      split_ifs with h
      · exact gaussianCoeff_nonneg n
      · exact le_rfl) (he t), ENNReal.toReal_ofReal]
  · rfl
  · exact tsum_nonneg (fun n => by
      split_ifs with h
      · exact gaussianCoeff_nonneg n
      · exact le_rfl)

theorem gaussianLatticeThetaPos_eq_thetaWeight
    {Ω : Type*} [MeasurableSpace Ω]
    (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (x : Ω) :
    gaussianLatticeThetaPos (t x) = gaussianThetaWeight t x := by
  unfold gaussianLatticeThetaPos gaussianThetaWeight WilsonCompletionReferenceLaw.thetaWeight
  apply tsum_congr
  intro n
  simp [ht x, gaussianCoeff]

theorem integrable_gaussianLatticeThetaPos
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (t : Ω → ℝ) (ht : ∀ x, 0 < t x)
    (hθ : Integrable (gaussianThetaWeight t) μ) :
    Integrable (fun x => gaussianLatticeThetaPos (t x)) μ := by
  simpa only [gaussianLatticeThetaPos_eq_thetaWeight t ht] using hθ

def productGaussianTheta
    {P Ω : Type*} [Fintype P] [MeasurableSpace Ω]
    (t : Ω → ℝ) (u : P → Ω) : ℝ :=
  ∏ p, gaussianLatticeThetaPos (t (u p))

theorem measurable_productGaussianTheta
    {P Ω : Type*} [Fintype P] [MeasurableSpace Ω]
    (t : Ω → ℝ) (htm : Measurable t) :
    Measurable (productGaussianTheta (P := P) t) := by
  change Measurable (fun u : P → Ω =>
    ∏ p, gaussianLatticeThetaPos (t (u p)))
  refine Finset.measurable_prod (f := fun p (u : P → Ω) =>
    gaussianLatticeThetaPos (t (u p))) (Finset.univ : Finset P) ?_
  intro p hp
  exact gaussianLatticeThetaPos_measurable.comp
    (htm.comp (measurable_pi_apply p))

theorem integrable_productGaussianTheta
    {P Ω : Type*} [Fintype P] [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ]
    (t : Ω → ℝ) (ht : ∀ x, 0 < t x)
    (hθ : Integrable (gaussianThetaWeight t) μ) :
    Integrable (productGaussianTheta (P := P) t) (Measure.pi (fun _ : P => μ)) := by
  change Integrable (fun u : P → Ω =>
    ∏ p, gaussianLatticeThetaPos (t (u p)))
    (Measure.pi (fun _ : P => μ))
  refine Integrable.fintype_prod (𝕜 := ℝ) (ι := P) (E := Ω)
    (f := fun _ : P => fun x : Ω => gaussianLatticeThetaPos (t x))
    (μ := fun _ : P => μ) ?_
  intro p
  simpa only [gaussianLatticeThetaPos_eq_thetaWeight t ht] using hθ

theorem integral_productGaussianTheta
    {P Ω : Type*} [Fintype P] [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ]
    (t : Ω → ℝ) (ht : ∀ x, 0 < t x)
    (hθ : Integrable (gaussianThetaWeight t) μ) :
    (∫ u, productGaussianTheta (P := P) t u ∂(Measure.pi (fun _ : P => μ))) =
      ∏ p : P, ∫ x, gaussianLatticeThetaPos (t x) ∂μ := by
  simpa only [productGaussianTheta] using
    (integral_fintype_prod_eq_prod
      (f := fun _ : P => fun x : Ω => gaussianLatticeThetaPos (t x))
      (μ := fun _ : P => μ))

private lemma gaussian_seriesKernel_integrable
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (t : P → ℝ) (ht : ∀ p, 0 < t p) :
    Integrable
      (fun x : E → Phase =>
        ∏ p, seriesKernel (fun n => gaussianCoeffComplex (t p) n)
          (flux A x p)) linkHaar := by
  have hsum (p : P) (x : E → Phase) :
      Summable (fun n : ℤ => gaussianCoeffComplex (t p) n *
        fourier n (flux A x p)) := by
    exact (summable_gaussianCoeff (ht p)).of_norm_bounded (fun n => by
      rw [norm_mul, show ‖fourier n (flux A x p)‖ = 1
        from Circle.norm_coe _, mul_one]
      simp [gaussianCoeffComplex, Real.norm_eq_abs,
        abs_of_nonneg (gaussianCoeff_nonneg n)])
  have hbound (p : P) (x : E → Phase) :
      ‖seriesKernel (fun n => gaussianCoeffComplex (t p) n)
          (flux A x p)‖ ≤ gaussianLatticeTheta (t p) := by
    have hn : Summable (fun n : ℤ =>
        ‖gaussianCoeffComplex (t p) n * fourier n (flux A x p)‖) := by
      have hc : Summable (fun n : ℤ => ‖gaussianCoeffComplex (t p) n‖) := by
        simpa only [gaussianCoeffComplex, Complex.norm_real, Real.norm_eq_abs] using
          (summable_gaussianCoeff (ht p))
      exact hc.congr (fun n => by
        rw [norm_mul, show ‖fourier n (flux A x p)‖ = 1
          from Circle.norm_coe _, mul_one])
    calc
      _ ≤ ∑' n : ℤ, ‖gaussianCoeffComplex (t p) n *
          fourier n (flux A x p)‖ := norm_tsum_le_tsum_norm hn
      _ = ∑' n : ℤ, gaussianCoeff (t p) n := by
        apply tsum_congr
        intro n
        rw [norm_mul, show ‖fourier n (flux A x p)‖ = 1
          from Circle.norm_coe _, mul_one]
        simp [gaussianCoeffComplex, Real.norm_eq_abs,
          abs_of_nonneg (gaussianCoeff_nonneg n)]
  let partialSum := fun (s : Finset ℤ) (x : E → Phase) =>
    ∏ p, ∑ n ∈ s, gaussianCoeffComplex (t p) n *
      fourier n (flux A x p)
  have hpartial_meas (s : Finset ℤ) :
      AEStronglyMeasurable (partialSum s) linkHaar := by
    have hcont : Continuous (fun x : E → Phase =>
        ∏ p, ∑ n ∈ s, gaussianCoeffComplex (t p) n *
          fourier n (flux A x p)) := by fun_prop
    exact hcont.aestronglyMeasurable
  have hpartial_lim : ∀ᵐ x : E → Phase ∂linkHaar,
      Tendsto (fun s : Finset ℤ => partialSum s x) atTop
        (𝓝 (∏ p, seriesKernel
          (fun n => gaussianCoeffComplex (t p) n) (flux A x p))) := by
    exact ae_of_all _ (fun x =>
      tendsto_finset_prod _ (fun p _ => (hsum p x).hasSum))
  have hmeas : AEStronglyMeasurable
      (fun x : E → Phase => ∏ p, seriesKernel
        (fun n => gaussianCoeffComplex (t p) n) (flux A x p)) linkHaar :=
    aestronglyMeasurable_of_tendsto_ae atTop hpartial_meas hpartial_lim
  refine (integrable_const (∏ p, gaussianLatticeTheta (t p))).mono' hmeas ?_
  exact ae_of_all _ (fun x => by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun p _ => hbound p x))

theorem gaussian_exterior_zero_le_productGaussianTheta
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (t : Ω → ℝ) (ht : ∀ x, 0 < t x) (u : P → Ω) :
    gaussianExteriorZero A (fun u p => t (u p)) u ≤ productGaussianTheta t u := by
  let tu : P → ℝ := fun p => t (u p)
  have htu : ∀ p, 0 < tu p := fun p => ht (u p)
  have hF := gaussian_seriesKernel_integrable A tu htu
  have hbound (x : E → Phase) :
      ‖∏ p, seriesKernel (fun n => gaussianCoeffComplex (tu p) n)
          (flux A x p)‖ ≤ ∏ p, gaussianLatticeTheta (tu p) := by
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      (fun p _ => by
        have hn : Summable (fun n : ℤ =>
            ‖gaussianCoeffComplex (tu p) n *
              fourier n (flux A x p)‖) := by
          have hc : Summable (fun n : ℤ => ‖gaussianCoeffComplex (tu p) n‖) := by
            simpa only [gaussianCoeffComplex, Complex.norm_real, Real.norm_eq_abs] using
              (summable_gaussianCoeff (htu p))
          exact hc.congr (fun n => by
            rw [norm_mul, show ‖fourier n (flux A x p)‖ = 1
              from Circle.norm_coe _, mul_one])
        calc
          ‖seriesKernel (fun n => gaussianCoeffComplex (tu p) n)
              (flux A x p)‖ ≤ ∑' n : ℤ,
              ‖gaussianCoeffComplex (tu p) n *
                fourier n (flux A x p)‖ := norm_tsum_le_tsum_norm hn
          _ = gaussianLatticeTheta (tu p) := by
            apply tsum_congr
            intro n
            rw [norm_mul, show ‖fourier n (flux A x p)‖ = 1
              from Circle.norm_coe _, mul_one]
            simp [gaussianCoeffComplex, Real.norm_eq_abs,
              abs_of_nonneg (gaussianCoeff_nonneg n)])
  have hi : (∫ x : E → Phase,
      ‖∏ p, seriesKernel (fun n => gaussianCoeffComplex (tu p) n)
        (flux A x p)‖ ∂linkHaar) ≤ ∏ p, gaussianLatticeTheta (tu p) := by
    have hmono := integral_mono_ae hF.norm
      (integrable_const (∏ p, gaussianLatticeTheta (tu p)))
      (ae_of_all _ hbound)
    simpa [integral_const] using hmono
  have hn : ‖completion A
      (fun p n => gaussianCoeffComplex (tu p) n) 0‖ ≤
      ∫ x : E → Phase, ‖∏ p, seriesKernel
        (fun n => gaussianCoeffComplex (tu p) n) (flux A x p)‖ ∂linkHaar := by
    simpa [completion, boundaryCharacter] using
      (norm_integral_le_integral_norm
        (fun x : E → Phase =>
          (∏ p, seriesKernel (fun n => gaussianCoeffComplex (tu p) n)
            (flux A x p)) * boundaryCharacter 0 x))
  have hr : (completion A
      (fun p n => gaussianCoeffComplex (tu p) n) 0).re ≤
      ∏ p, gaussianLatticeTheta (tu p) :=
    (Complex.re_le_norm _).trans (hn.trans hi)
  change (completion A (fun p n => gaussianCoeffComplex (tu p) n) 0).re ≤
    ∏ p, gaussianLatticeThetaPos (tu p)
  have heq : (fun p => gaussianLatticeTheta (tu p)) =
      (fun p => gaussianLatticeThetaPos (tu p)) := by
    funext p
    exact (gaussianLatticeTheta_eq_pos (t := tu p) (htu p)).symm
  rw [← heq]
  exact hr

theorem fullPrecisionWeight_le_productGaussianTheta
    {P E Ω : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    [MeasurableSpace Ω]
    (A : P → E → ℤ) (column : E → ℤ) (t : Ω → ℝ)
    (ht : ∀ x, 0 < t x) (u : P → Ω) (x : Ω) :
    fullPrecisionWeight
        (gaussianExteriorZero A (fun u p => t (u p)))
        (fun u x => gaussianCompletionWeight A (fun p => t (u p)) column t x)
        (u, x) ≤
      productGaussianTheta t u * gaussianLatticeThetaPos (t x) := by
  have ha := gaussian_exterior_zero_le_productGaussianTheta A t ht u
  have hw := gaussian_completion_weight_bounds A (fun p => t (u p))
    (fun p => ht (u p)) column t ht x
  have hprod : gaussianLatticeThetaPos (t x) = gaussianThetaWeight t x :=
    gaussianLatticeThetaPos_eq_thetaWeight t ht x
  unfold fullPrecisionWeight
  change gaussianExteriorZero A (fun u p => t (u p)) u *
      gaussianCompletionWeight A (fun p => t (u p)) column t x ≤ _
  rw [hprod]
  have hp : 0 ≤ productGaussianTheta t u := by
    unfold productGaussianTheta
    exact Finset.prod_nonneg (fun p _ => gaussianLatticeTheta_nonneg _)
  exact mul_le_mul ha hw.2 (le_trans zero_le_one hw.1) hp

end
end RecognitionPhysics.Derivation.Foundation.WilsonGaussianProductLaw
