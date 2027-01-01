import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace RecognitionPhysics.Derivation.Foundation.WilsonBesselK0Bound

open MeasureTheory Real
open scoped BigOperators
noncomputable section

def besselK0 (β : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-β * Real.cosh x)

theorem cosh_ge_one_add_half_sq (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have h := (Real.hasSum_cosh x).summable.sum_le_tsum ({0, 1} : Finset ℕ)
    (fun n _ => by rw [pow_mul]; positivity)
  rw [(Real.hasSum_cosh x).tsum_eq] at h
  norm_num at h ⊢
  exact h

theorem exp_cosh_le_gaussian {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    Real.exp (-β * Real.cosh x) ≤
      Real.exp (-β) * Real.exp (-(β / 2) * x ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (cosh_ge_one_add_half_sq x) hβ.le
  nlinarith

theorem integrable_besselK0_kernel {β : ℝ} (hβ : 0 < β) :
    Integrable (fun x : ℝ => Real.exp (-β * Real.cosh x)) := by
  apply ((integrable_exp_neg_mul_sq (by positivity : 0 < β / 2)).const_mul
    (Real.exp (-β))).mono'
    (by fun_prop : AEStronglyMeasurable (fun x : ℝ => Real.exp (-β * Real.cosh x)))
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using exp_cosh_le_gaussian hβ x

theorem besselK0_nonneg (β : ℝ) : 0 ≤ besselK0 β :=
  integral_nonneg (fun _ => (Real.exp_pos _).le)

theorem besselK0_le_gaussian {β : ℝ} (hβ : 0 < β) :
    besselK0 β ≤ Real.exp (-β) * Real.sqrt (Real.pi / (2 * β)) := by
  have h := integral_mono (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (integrable_besselK0_kernel hβ).restrict
    (((integrable_exp_neg_mul_sq (by positivity : 0 < β / 2)).const_mul
      (Real.exp (-β))).restrict)
    (exp_cosh_le_gaussian hβ)
  rw [integral_const_mul, integral_gaussian_Ioi] at h
  have hs : Real.sqrt (Real.pi / (β / 2)) / 2 = Real.sqrt (Real.pi / (2 * β)) := by
    have hl := Real.sq_sqrt (by positivity : 0 ≤ Real.pi / (β / 2))
    have hr := Real.sq_sqrt (by positivity : 0 ≤ Real.pi / (2 * β))
    have he : Real.pi / (β / 2) = 4 * (Real.pi / (2 * β)) := by field_simp; ring
    nlinarith [Real.sqrt_nonneg (Real.pi / (β / 2)),
      Real.sqrt_nonneg (Real.pi / (2 * β))]
  simpa only [besselK0, hs] using h

end
end RecognitionPhysics.Derivation.Foundation.WilsonBesselK0Bound
