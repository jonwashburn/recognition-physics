import RecognitionPhysics.Physics.Gravity.ConnectionCurvature

namespace RecognitionPhysics.Physics.Gravity.RaisedCurvature

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open CoordinateMatrices ConnectionCurvature

variable (g : SmoothMetric)

theorem inverse_rule (i : Fin 4) (x : Coord) :
    d i g.inv x = -(gamma g i x * g.inv x + g.inv x * (gamma g i x).transpose) := by
  apply Matrix.ext
  intro a b
  simp only [d, Matrix.of_apply, metric_compat_contra, Matrix.neg_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.transpose_apply, gamma, Finset.sum_add_distrib,
    mul_comm (g.inv x a _)]

theorem inverse_second (i j : Fin 4) (x : Coord) :
    d i (d j g.inv) x =
      -((d i (gamma g j) x * g.inv x + gamma g j x * d i g.inv x) +
       (d i g.inv x * (gamma g j x).transpose + g.inv x * (d i (gamma g j) x).transpose)) := by
  have h := gamma_smooth g j
  have v := g.inv_smooth
  rw [show d j g.inv = _ from funext (inverse_rule g j), d_neg,
    d_add i x (mul_smooth h v) (mul_smooth v (transpose_smooth h)),
    d_mul i x h v, d_mul i x v (transpose_smooth h), d_transpose]

/-- Raise the second curvature index. -/
def raised (i j : Fin 4) (x : Coord) := curvature g i j x * g.inv x

theorem raised_smooth (i j : Fin 4) : ContDiff ℝ ∞ (raised g i j) :=
  mul_smooth (curvature_smooth g i j) g.inv_smooth

theorem raised_plane (i j : Fin 4) (x : Coord) : raised g j i x = -raised g i j x := by
  rw [raised, raised, swap g i j, Matrix.neg_mul]

theorem raised_skew (i j : Fin 4) (x : Coord) :
    (raised g i j x).transpose = -raised g i j x := by
  apply eq_neg_iff_add_eq_zero.mpr
  calc
    _ = d j (d i g.inv) x - d i (d j g.inv) x := by
      rw [inverse_second, inverse_second, inverse_rule, inverse_rule, raised,
        Matrix.transpose_mul, g.inv_symm]
      simp only [curvature, Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul]
      noncomm_ring
    _ = 0 := sub_eq_zero.mpr (commute j x i g.inv_smooth)

theorem raised_compat (k i j : Fin 4) (x : Coord) :
    d k (raised g i j) x + gamma g k x * raised g i j x +
      raised g i j x * (gamma g k x).transpose = exterior g k i j x * g.inv x := by
  unfold raised ConnectionCurvature.exterior
  rw [d_mul k x (curvature_smooth g i j) g.inv_smooth, inverse_rule]
  noncomm_ring

end

end RecognitionPhysics.Physics.Gravity.RaisedCurvature
