import RecognitionPhysics.Physics.Gravity.VolumeDirection

namespace RecognitionPhysics.Physics.Gravity.ExponentialMetric

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

def warp (x : Coord) := Real.exp (2 * x 0)

theorem warp_pos (x : Coord) : 0 < warp x := Real.exp_pos _

theorem warp_smooth : ContDiff ℝ ∞ warp := by unfold warp; fun_prop

theorem warp_partial (i : Fin 4) (x : Coord) :
    partialDeriv i warp x = if i = 0 then 2 * warp x else 0 := by
  have hd : DifferentiableAt ℝ (fun y : Coord => y 0) x := by fun_prop
  unfold partialDeriv warp
  rw [fderiv_exp (by fun_prop), fderiv_const_mul hd, (hasFDerivAt_apply (𝕜 := ℝ) 0 x).fderiv]
  by_cases h : i = 0
  · simp [h, mul_comm]
  · simp [h, Ne.symm h]

def weight (x : Coord) (i : Fin 4) := if i = 0 then -1 else warp x

theorem weight_ne (x : Coord) (i : Fin 4) : weight x i ≠ 0 := by
  by_cases h : i = 0 <;> simp [weight, h, (warp_pos x).ne.symm]

/-- The diagonal entries are −q and three copies of q exp(2x₀). -/
def metric (q : ℝ) (hq : q ≠ 0) : SmoothMetric where
  val x := Matrix.diagonal (fun i => q * weight x i)
  symm _ := Matrix.diagonal_transpose _
  nondeg x := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero hq (weight_ne x i)
  smooth := by
    apply contDiff_of_matrix_apply
    intro i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq]
      apply contDiff_const.mul
      unfold weight
      by_cases he : i = 0
      · simp only [if_pos he, contDiff_const]
      · simpa only [if_neg he] using warp_smooth
    · simp [h, contDiff_const]

variable (q : ℝ) (hq : q ≠ 0)

theorem entries (x : Coord) (i j : Fin 4) :
    (metric q hq).val x i j = if i = j then q * weight x i else 0 :=
  Matrix.diagonal_apply _ _ _

theorem metric_partial (x : Coord) (i j k : Fin 4) :
    partialDeriv i (fun y => (metric q hq).val y j k) x =
    if j = k ∧ j ≠ 0 ∧ i = 0 then q * (2 * warp x) else 0 := by
  by_cases h : j = k
  · subst k
    by_cases hj : j = 0
    · simp [entries, weight, hj]
    · simp [entries, weight, hj]
      rw [partialDeriv_const_mul i q (warp_smooth.differentiable (by simp) x), warp_partial]
      simp [mul_ite]
  · simp [entries, h]

end

end RecognitionPhysics.Physics.Gravity.ExponentialMetric
