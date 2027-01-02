import Mathlib
import RecognitionPhysics.Physics.Gravity.EinsteinHilbert

namespace RecognitionPhysics.Physics.Gravity.CoordinateMatrices

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

def d (k : Fin 4) (F : Coord → Mat4) (x : Coord) : Mat4 :=
  Matrix.of fun a b => partialDeriv k (fun y => F y a b) x

variable {F H : Coord → Mat4} (k : Fin 4) (x : Coord)

theorem d_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (d k F) :=
  contDiff_of_matrix_apply fun i j => partialDeriv_contDiff_infty k (contDiff_matrix_apply h i j)

theorem commute (i : Fin 4) (h : ContDiff ℝ ∞ F) : d k (d i F) x = d i (d k F) x :=
  Matrix.ext fun a b => partialDeriv_comm_infty k i (contDiff_matrix_apply h a b) x

theorem transpose_smooth (h : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (fun y => (F y).transpose) :=
  contDiff_of_matrix_apply fun i j => contDiff_matrix_apply h j i

theorem d_transpose (F : Coord → Mat4) :
    d k (fun y => (F y).transpose) x = (d k F x).transpose := rfl

theorem d_neg (F : Coord → Mat4) : d k (fun y => -F y) x = -d k F x :=
  Matrix.ext fun a b => partialDeriv_neg k (fun y => F y a b) x

variable (hf : ContDiff ℝ ∞ F) (hh : ContDiff ℝ ∞ H)
include hf hh

theorem d_add : d k (fun y => F y + H y) x = d k F x + d k H x :=
  Matrix.ext fun i j => partialDeriv_add k
    ((contDiff_matrix_apply hf i j).differentiable (by simp) x)
    ((contDiff_matrix_apply hh i j).differentiable (by simp) x)

theorem d_sub : d k (fun y => F y - H y) x = d k F x - d k H x :=
  Matrix.ext fun i j => partialDeriv_sub k
    ((contDiff_matrix_apply hf i j).differentiable (by simp) x)
    ((contDiff_matrix_apply hh i j).differentiable (by simp) x)

theorem mul_smooth : ContDiff ℝ ∞ (fun y => F y * H y) := by
  apply contDiff_of_matrix_apply
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun l _ => (contDiff_matrix_apply hf i l).mul (contDiff_matrix_apply hh l j)

theorem d_mul : d k (fun y => F y * H y) x = d k F x * H x + F x * d k H x := by
  apply Matrix.ext
  intro i j
  have hu (l : Fin 4) (_ : l ∈ Finset.univ) :
      DifferentiableAt ℝ (fun y => F y i l * H y l j) x :=
    ((contDiff_matrix_apply hf i l).mul (contDiff_matrix_apply hh l j)).differentiable (by simp) x
  simp only [d, Matrix.of_apply, Matrix.mul_apply, Matrix.add_apply, partialDeriv_sum k hu,
    partialDeriv_mul k ((contDiff_matrix_apply hf i _).differentiable (by simp) x)
      ((contDiff_matrix_apply hh _ j).differentiable (by simp) x), Finset.sum_add_distrib]

end

end RecognitionPhysics.Physics.Gravity.CoordinateMatrices
