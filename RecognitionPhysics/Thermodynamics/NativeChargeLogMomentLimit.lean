import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace RecognitionPhysics.Thermodynamics.NativeChargeLogMomentLimit

open Filter
open scoped Topology

theorem log_growth_of_exponential_bounds (f : ℝ → ℝ) (lambda L U : ℝ)
    (hL : 0 < L) (hU : 0 < U)
    (hf : ∀ t : ℝ, 0 ≤ t →
      Real.exp (lambda * t) * L ≤ f t ∧ f t ≤ Real.exp (lambda * t) * U) :
    Tendsto (fun t : ℝ => Real.log (f t) / t) atTop (𝓝 lambda) := by
  have bound_limit (a : ℝ) :
      Tendsto (fun t : ℝ => lambda + a / t) atTop (𝓝 lambda) := by
    have h : Tendsto (fun t : ℝ => lambda + a / t) atTop (𝓝 (lambda + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    simpa using h
  apply (bound_limit (Real.log L)).squeeze' (bound_limit (Real.log U))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hl := (hf t ht.le).1
    have hlog := Real.log_le_log (mul_pos (Real.exp_pos _) hL) hl
    rw [Real.log_mul (Real.exp_ne_zero _) hL.ne', Real.log_exp] at hlog
    have hd := div_le_div_of_nonneg_right hlog ht.le
    convert hd using 1 <;> field_simp [ht.ne'] <;> ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpos : 0 < f t := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hL) (hf t ht.le).1
    have hlog := Real.log_le_log hpos (hf t ht.le).2
    rw [Real.log_mul (Real.exp_ne_zero _) hU.ne', Real.log_exp] at hlog
    have hd := div_le_div_of_nonneg_right hlog ht.le
    convert hd using 1 <;> field_simp [ht.ne'] <;> ring

end RecognitionPhysics.Thermodynamics.NativeChargeLogMomentLimit
