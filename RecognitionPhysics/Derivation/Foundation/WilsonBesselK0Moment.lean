import RecognitionPhysics.Derivation.Foundation.WilsonBesselK0Bound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace RecognitionPhysics.Derivation.Foundation.WilsonBesselK0Moment

open MeasureTheory Real Filter
open WilsonBesselK0Bound
open scoped Topology
noncomputable section

def momentKernel (β x : ℝ) : ℝ := x * Real.sinh x * Real.exp (-β * Real.cosh x)

theorem momentKernel_nonneg {β x : ℝ} (hx : 0 ≤ x) : 0 ≤ momentKernel β x := by
  unfold momentKernel
  exact mul_nonneg (mul_nonneg hx (Real.sinh_nonneg_iff.mpr hx)) (Real.exp_pos _).le

theorem momentKernel_le {β x : ℝ} (hβ : 0 < β) (hx : 0 ≤ x) :
    momentKernel β x ≤ (8 / β ^ 2) * Real.exp (-(β / 2) * Real.cosh x) := by
  have hcx : x ≤ Real.cosh x := by
    have h := cosh_ge_one_add_half_sq x
    nlinarith [sq_nonneg (x - 1)]
  have hxc : x * Real.sinh x ≤ Real.cosh x ^ 2 := by
    calc
      x * Real.sinh x ≤ x * Real.cosh x :=
        mul_le_mul_of_nonneg_left (Real.sinh_lt_cosh (x := x)).le hx
      _ ≤ Real.cosh x * Real.cosh x :=
        mul_le_mul_of_nonneg_right hcx (Real.cosh_pos x).le
      _ = _ := by ring
  have he := Real.pow_div_factorial_le_exp (β / 2 * Real.cosh x)
    (by positivity : 0 ≤ β / 2 * Real.cosh x) 2
  norm_num at he
  have hmul := mul_le_mul_of_nonneg_right he (Real.exp_pos (-β * Real.cosh x)).le
  have hexp : Real.exp (β / 2 * Real.cosh x) * Real.exp (-β * Real.cosh x) =
      Real.exp (-(β / 2) * Real.cosh x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp] at hmul
  have hdiv : Real.cosh x ^ 2 * Real.exp (-β * Real.cosh x) ≤
      (8 / β ^ 2) * Real.exp (-(β / 2) * Real.cosh x) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hβ)).2
    nlinarith [hmul]
  exact (mul_le_mul_of_nonneg_right hxc (Real.exp_pos _).le).trans hdiv

theorem integrableOn_momentKernel {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (momentKernel β) (Set.Ioi (0 : ℝ)) := by
  apply (((integrable_besselK0_kernel (by positivity : 0 < β / 2)).const_mul
    (8 / β ^ 2)).restrict).mono'
    (by unfold momentKernel; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (momentKernel_nonneg hx.le)]
  exact momentKernel_le hβ hx.le

theorem boundary_term_tendsto_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun x : ℝ => x * Real.exp (-β * Real.cosh x)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun x : ℝ => x * Real.exp (-β * x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 β hβ
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    apply mul_le_mul_of_nonneg_left _ hx
    apply Real.exp_le_exp.mpr
    have h := cosh_ge_one_add_half_sq x
    have hcx : x ≤ Real.cosh x := by nlinarith [sq_nonneg (x - 1)]
    nlinarith

theorem integral_momentKernel {β : ℝ} (hβ : 0 < β) :
    (∫ x in Set.Ioi (0 : ℝ), momentKernel β x) = besselK0 β / β := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x * Real.exp (-β * Real.cosh x))
      (Real.exp (-β * Real.cosh x) - β * momentKernel β x) x := by
    have h := (hasDerivAt_id x).mul
      (((Real.hasDerivAt_cosh x).const_mul (-β)).exp)
    convert h using 1 <;> simp only [momentKernel, id_eq] <;> ring
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ => hd x)
    ((integrable_besselK0_kernel hβ).restrict.sub
      ((integrableOn_momentKernel hβ).const_mul β))
    (boundary_term_tendsto_zero hβ)
  rw [integral_sub (integrable_besselK0_kernel hβ).restrict
    ((integrableOn_momentKernel hβ).const_mul β), integral_const_mul] at hi
  simp only [zero_mul, sub_zero] at hi
  apply (eq_div_iff hβ.ne').2
  dsimp [besselK0]
  linarith

end
end RecognitionPhysics.Derivation.Foundation.WilsonBesselK0Moment
