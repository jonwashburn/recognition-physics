import RecognitionPhysics.Derivation.Foundation.WilsonBesselK0Moment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorDensityBound

open MeasureTheory Real
open WilsonBesselK0Bound WilsonBesselK0Moment
noncomputable section

def yorKernel (β t x : ℝ) : ℝ :=
  Real.exp (-(x ^ 2) / (2 * t)) * Real.exp (-β * Real.cosh x) *
    Real.sinh x * Real.sin (Real.pi * x / t)

def yorTheta (β t : ℝ) : ℝ :=
  β * Real.exp (Real.pi ^ 2 / (2 * t)) /
    Real.sqrt (2 * Real.pi ^ 3 * t) *
      ∫ x in Set.Ioi (0 : ℝ), yorKernel β t x

theorem abs_yorKernel_le {β t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    |yorKernel β t x| ≤ (Real.pi / t) * momentKernel β x := by
  have hg : Real.exp (-(x ^ 2) / (2 * t)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x)) (by positivity)
  have hs : |Real.sin (Real.pi * x / t)| ≤ Real.pi * x / t := by
    simpa only [abs_of_nonneg (by positivity : 0 ≤ Real.pi * x / t)] using
      (Real.abs_sin_le_abs (x := Real.pi * x / t))
  have he : 0 ≤ Real.exp (-β * Real.cosh x) * Real.sinh x :=
    mul_nonneg (Real.exp_pos _).le (Real.sinh_nonneg_iff.mpr hx)
  calc
    |yorKernel β t x| = Real.exp (-(x ^ 2) / (2 * t)) *
        (Real.exp (-β * Real.cosh x) * Real.sinh x) *
          |Real.sin (Real.pi * x / t)| := by
      simp only [yorKernel, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx)]
      ring
    _ ≤ (1 * (Real.exp (-β * Real.cosh x) * Real.sinh x)) *
        (Real.pi * x / t) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hg he) hs (abs_nonneg _) (by positivity)
    _ = (Real.pi / t) * momentKernel β x := by unfold momentKernel; ring

theorem integrableOn_yorKernel {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    IntegrableOn (yorKernel β t) (Set.Ioi (0 : ℝ)) := by
  apply ((integrableOn_momentKernel hβ).const_mul (Real.pi / t)).mono'
    (by unfold yorKernel; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact abs_yorKernel_le ht hx.le

theorem abs_integral_yorKernel_le {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    |∫ x in Set.Ioi (0 : ℝ), yorKernel β t x| ≤
      (Real.pi / t) * (besselK0 β / β) := by
  calc
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), |yorKernel β t x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), (Real.pi / t) * momentKernel β x := by
      apply integral_mono_ae (integrableOn_yorKernel hβ ht).abs
        ((integrableOn_momentKernel hβ).const_mul (Real.pi / t))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact abs_yorKernel_le ht hx.le
    _ = _ := by rw [integral_const_mul, integral_momentKernel hβ]

theorem abs_yorTheta_le {β t : ℝ} (hβ : 0 < β) (ht : 0 < t) :
    |yorTheta β t| ≤
      (Real.pi * besselK0 β / Real.sqrt (2 * Real.pi ^ 3)) *
        Real.exp (Real.pi ^ 2 / (2 * t)) * t ^ (-(3 / 2 : ℝ)) := by
  have hp : 0 ≤ β * Real.exp (Real.pi ^ 2 / (2 * t)) /
      Real.sqrt (2 * Real.pi ^ 3 * t) := by positivity
  have hpow : t ^ (-(3 / 2 : ℝ)) = (t * Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs : Real.sqrt (2 * Real.pi ^ 3 * t) =
      Real.sqrt (2 * Real.pi ^ 3) * Real.sqrt t :=
    Real.sqrt_mul (by positivity) t
  calc
    |yorTheta β t| ≤
        (β * Real.exp (Real.pi ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi ^ 3 * t)) *
          ((Real.pi / t) * (besselK0 β / β)) := by
      rw [yorTheta, abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (abs_integral_yorKernel_le hβ ht) hp
    _ = _ := by rw [hs, hpow]; field_simp

theorem measurable_yorTheta (β : ℝ) : Measurable (yorTheta β) := by
  have hk : Measurable (Function.uncurry (yorKernel β)) := by
    unfold yorKernel Function.uncurry
    fun_prop
  have hi := hk.stronglyMeasurable.integral_prod_right
    (ν := volume.restrict (Set.Ioi (0 : ℝ)))
  exact (by fun_prop : Measurable (fun t : ℝ =>
      β * Real.exp (Real.pi ^ 2 / (2 * t)) / Real.sqrt (2 * Real.pi ^ 3 * t))).mul
    hi.measurable

theorem yorTheta_tail_domination {β T t : ℝ} (hβ : 0 < β) (hT : 0 < T)
    (ht : T ≤ t) :
    |yorTheta β t| ≤
      ((Real.pi * besselK0 β / Real.sqrt (2 * Real.pi ^ 3)) *
        Real.exp (Real.pi ^ 2 / (2 * T))) * t ^ (-(3 / 2 : ℝ)) := by
  have harg : Real.pi ^ 2 / (2 * t) ≤ Real.pi ^ 2 / (2 * T) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  exact (abs_yorTheta_le hβ (hT.trans_le ht)).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg)
        (div_nonneg (mul_nonneg Real.pi_pos.le (besselK0_nonneg β)) (Real.sqrt_nonneg _)))
      (Real.rpow_nonneg (hT.trans_le ht).le _))

theorem integrableOn_yorTheta_tail {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    IntegrableOn (yorTheta β) (Set.Ioi T) := by
  apply ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hT).const_mul
    ((Real.pi * besselK0 β / Real.sqrt (2 * Real.pi ^ 3)) *
      Real.exp (Real.pi ^ 2 / (2 * T)))).mono'
    (measurable_yorTheta β).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact yorTheta_tail_domination hβ hT ht.le

theorem integral_abs_yorTheta_tail_le {β T : ℝ} (hβ : 0 < β) (hT : 0 < T) :
    (∫ t in Set.Ioi T, |yorTheta β t|) ≤
      (2 * Real.pi * besselK0 β / Real.sqrt (2 * Real.pi ^ 3)) *
        Real.exp (Real.pi ^ 2 / (2 * T)) / Real.sqrt T := by
  have h := integral_mono_ae (integrableOn_yorTheta_tail hβ hT).abs
    ((integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hT).const_mul
      ((Real.pi * besselK0 β / Real.sqrt (2 * Real.pi ^ 3)) *
        Real.exp (Real.pi ^ 2 / (2 * T))))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact yorTheta_tail_domination hβ hT ht.le)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hT] at h
  have hp : T ^ (-(3 / 2 : ℝ) + 1) = (Real.sqrt T)⁻¹ := by
    rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg hT.le, ← Real.sqrt_eq_rpow]
  rw [hp] at h
  convert h using 1 <;> ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorDensityBound
