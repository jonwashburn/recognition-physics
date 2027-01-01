import RecognitionPhysics.Derivation.Foundation.WilsonGaussianTheta
import RecognitionPhysics.Derivation.Foundation.WilsonFourierCompletion

namespace RecognitionPhysics.Derivation.Foundation.WilsonGaussianCompletion

open Complex Real MeasureTheory
open scoped BigOperators Topology
open WilsonFiniteCharacterExpansion WilsonFourierCompletion
open WilsonGaussianTheta
noncomputable section

def gaussianCoeff (t : ℝ) (n : ℤ) : ℝ :=
  Real.exp (-t * (n : ℝ) ^ 2 / 2)

def gaussianCoeffComplex (t : ℝ) (n : ℤ) : ℂ :=
  (gaussianCoeff t n : ℂ)

private lemma gaussianCoeff_complex_eq_theta_term
    {t : ℝ} (ht : 0 < t) (n : ℤ) :
    gaussianCoeffComplex t n = nativeGaussianThetaTerm (t / (2 * π)) 0 n := by
  unfold gaussianCoeffComplex gaussianCoeff nativeGaussianThetaTerm
  rw [ofReal_exp]
  congr 1
  push_cast
  ring_nf
  field_simp [Real.pi_ne_zero]

theorem summable_gaussianCoeff {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => |gaussianCoeff t n|) := by
  have ha : 0 < t / (2 * π) := by positivity
  have hθ := summable_native_gaussian_theta ha 0
  have hc : Summable (fun n : ℤ => gaussianCoeffComplex t n) := by
    apply hθ.congr
    intro n
    exact (gaussianCoeff_complex_eq_theta_term ht n).symm
  have hn := hc.norm
  simpa only [gaussianCoeffComplex, Complex.norm_real, Real.norm_eq_abs] using hn

theorem summable_gaussianCoeffComplex {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℤ => gaussianCoeffComplex t n) := by
  have ha : 0 < t / (2 * π) := by positivity
  have hθ := summable_native_gaussian_theta ha 0
  apply hθ.congr
  intro n
  exact (gaussianCoeff_complex_eq_theta_term ht n).symm

theorem gaussianCoeff_nonneg {t : ℝ} (n : ℤ) : 0 ≤ gaussianCoeff t n := by
  unfold gaussianCoeff
  exact (Real.exp_pos _).le

theorem gaussian_seriesKernel_coe
    {t : ℝ} (ht : 0 < t) (angle : ℝ) :
    seriesKernel (fun n => gaussianCoeffComplex t n) (angle : Phase) =
      nativeGaussianTheta (t / (2 * π)) (angle / (2 * π)) := by
  unfold seriesKernel nativeGaussianTheta
  apply tsum_congr
  intro n
  unfold gaussianCoeffComplex gaussianCoeff nativeGaussianThetaTerm
  rw [fourier_coe_apply]
  dsimp only
  rw [ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

theorem gaussian_seriesKernel_eq_norm
    {t : ℝ} (ht : 0 < t) (x : Phase) :
    seriesKernel (fun n => gaussianCoeffComplex t n) x =
      (‖seriesKernel (fun n => gaussianCoeffComplex t n) x‖ : ℂ) := by
  obtain ⟨angle, hangle⟩ := QuotientAddGroup.mk_surjective x
  rw [← hangle, gaussian_seriesKernel_coe ht angle]
  let z := nativeGaussianTheta (t / (2 * π)) (angle / (2 * π))
  have ha : 0 < t / (2 * π) := by positivity
  have hzre : 0 < z.re := native_gaussian_theta_real_pos ha _
  have hzim : z.im = 0 := native_gaussian_theta_im_eq_zero ha _
  have hzreal : z = (z.re : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using hzim
  have hzrn : z.re = ‖z‖ := by
    rw [hzreal, Complex.ofReal_re, norm_real, Real.norm_eq_abs,
      abs_of_nonneg hzre.le]
  apply Complex.ext
  · simpa [z] using hzrn
  · simpa [z] using hzim

theorem gaussian_completion_nonnegative
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (t : P → ℝ) (ht : ∀ p, 0 < t p) (v : E → ℤ) :
    0 ≤ (completion A (fun p n => gaussianCoeffComplex (t p) n) v).re ∧
      (completion A (fun p n => gaussianCoeffComplex (t p) n) v).im = 0 := by
  apply completion_nonnegative A (fun p n => gaussianCoeff (t p) n)
    (fun p => summable_gaussianCoeff (ht p))
    (fun p n => gaussianCoeff_nonneg n) v

theorem gaussian_completion_norm_le_zero
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (t : P → ℝ) (ht : ∀ p, 0 < t p) (v : E → ℤ) :
    ‖completion A (fun p n => gaussianCoeffComplex (t p) n) v‖ ≤
      (completion A (fun p n => gaussianCoeffComplex (t p) n) 0).re := by
  apply completion_norm_le_zero A (fun p n => gaussianCoeffComplex (t p) n)
    (fun p x => gaussian_seriesKernel_eq_norm (ht p) x) v

theorem gaussian_completion_zero_re_ge_one
    {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]
    (A : P → E → ℤ) (t : P → ℝ) (ht : ∀ p, 0 < t p) :
    1 ≤ (completion A (fun p n => gaussianCoeffComplex (t p) n) 0).re := by
  have hnorm (p : P) :
      Summable (fun n : ℤ => ‖gaussianCoeffComplex (t p) n‖) := by
    have h := summable_gaussianCoeff (ht p)
    simpa only [gaussianCoeffComplex, Complex.norm_real, Real.norm_eq_abs] using h
  have hlim := completion_limit A (fun p n => gaussianCoeffComplex (t p) n) hnorm 0
  apply ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp hlim)
  filter_upwards [Filter.eventually_ge_atTop ({0} : Finset ℤ)] with s hs
  dsimp only [Function.comp_apply]
  have hzero : (0 : ℤ) ∈ s := hs (by simp)
  have he : completionPartial A (fun p n => gaussianCoeffComplex (t p) n) 0 s =
      ((∑ n : P → s, if ∀ e, charge A (fun p => (n p : ℤ)) e = 0
        then ∏ p, gaussianCoeff (t p) (n p) else 0 : ℝ) : ℂ) := by
    simp only [completionPartial, Complex.ofReal_sum, Complex.ofReal_prod,
      apply_ite, Complex.ofReal_zero, gaussianCoeffComplex, Pi.zero_apply]
  have hnon (n : P → s) :
      0 ≤ (if ∀ e, charge A (fun p => (n p : ℤ)) e = 0
        then ∏ p, gaussianCoeff (t p) (n p) else 0) := by
    split_ifs
    · exact Finset.prod_nonneg (fun p _ => gaussianCoeff_nonneg (n p))
    · exact le_rfl
  let z : P → s := fun _ => ⟨0, hzero⟩
  have hzcharge : ∀ e, charge A (fun p => (z p : ℤ)) e = 0 := by
    intro e
    simp [charge, z]
  have hzterm :
      (if ∀ e, charge A (fun p => (z p : ℤ)) e = 0
        then ∏ p, gaussianCoeff (t p) (z p) else 0) = 1 := by
    simp only [hzcharge, if_true]
    simp [z, gaussianCoeff]
  have hle := Finset.single_le_sum (fun n _ => hnon n) (Finset.mem_univ z)
  rw [he, Complex.ofReal_re]
  simpa [hzterm] using hle

end
end RecognitionPhysics.Derivation.Foundation.WilsonGaussianCompletion
