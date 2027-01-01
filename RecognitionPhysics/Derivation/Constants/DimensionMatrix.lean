import Mathlib

namespace RecognitionPhysics.Derivation
namespace Constants
namespace DimensionMatrix
noncomputable section

def cHbarGDimension (a b d : ℤ) : ℤ × ℤ × ℤ :=
  (a + 2 * b + 3 * d, -a - b - 2 * d, b - d)

def dimMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of ![![1, 2, 3], ![-1, -1, -2], ![0, 1, -1]]

theorem dimMatrix_det : dimMatrix.det = -2 := by
  simp [dimMatrix, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_fin_one]

theorem dimension_matrix_c_hbar_G_det_nonzero : dimMatrix.det ≠ 0 := by
  rw [dimMatrix_det]; norm_num

theorem no_nontrivial_dimensionless_monomial {a b d : ℤ}
    (h : cHbarGDimension a b d = (0, 0, 0)) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  unfold cHbarGDimension at h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨hL, hT, hM⟩
  omega

theorem dimensionless_theory_needs_anchor {a b d : ℤ}
    (hDimensionless : cHbarGDimension a b d = (0, 0, 0)) :
    a = 0 ∧ b = 0 ∧ d = 0 :=
  no_nontrivial_dimensionless_monomial hDimensionless

end

end DimensionMatrix
end Constants
end RecognitionPhysics.Derivation
