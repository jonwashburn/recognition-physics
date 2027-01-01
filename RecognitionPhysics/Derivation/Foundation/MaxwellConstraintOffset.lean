import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.MaxwellConstraintOffset

open Matrix

noncomputable section

def support (i : Fin 10) : Finset (Fin 4) :=
  ![{1, 2, 3}, {0, 2, 3}, {0, 1, 3}, {0, 1, 2},
    {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}] i

theorem supports_separate : ∀ i j : Fin 10, i ≠ j →
    ∃ a : Fin 4, (a ∈ support i ∧ a ∉ support j) ∨
      (a ∉ support i ∧ a ∈ support j) := by
  decide

def coordinateProjector (a : Fin 4) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.diagonal (fun i => if a ∈ support i then 1 else 0)

theorem offDiagonal_eq_zero
    (B : Matrix (Fin 10) (Fin 10) ℂ)
    (hB : ∀ a, B * coordinateProjector a = coordinateProjector a * B)
    (i j : Fin 10) (hij : i ≠ j) : B i j = 0 := by
  obtain ⟨a, ha | ha⟩ := supports_separate i j hij
  · have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℂ => M i j) (hB a)
    simpa only [coordinateProjector, Matrix.mul_diagonal, Matrix.diagonal_mul,
      if_pos ha.1, if_neg ha.2, mul_zero, one_mul] using h.symm
  · have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℂ => M i j) (hB a)
    simpa only [coordinateProjector, Matrix.mul_diagonal, Matrix.diagonal_mul,
      if_neg ha.1, if_pos ha.2, mul_one, zero_mul] using h

theorem eq_diagonal_of_coordinate_constraints
    (B : Matrix (Fin 10) (Fin 10) ℂ)
    (hB : ∀ a, B * coordinateProjector a = coordinateProjector a * B) :
    B = Matrix.diagonal (fun i => B i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    exact (Matrix.diagonal_apply_eq (fun i => B i i) i).symm
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact offDiagonal_eq_zero B hB i j hij

def PreservesRealField (B : Matrix (Fin 10) (Fin 10) ℂ) : Prop :=
  ∀ i j, star (B i j) = -B i j

theorem constant_offset_eq_zero
    (B : Matrix (Fin 10) (Fin 10) ℂ)
    (hHerm : B.IsHermitian)
    (hReal : PreservesRealField B)
    (hGauss : ∀ a, B * coordinateProjector a = coordinateProjector a * B) :
    B = 0 := by
  ext i j
  by_cases hij : i = j
  · subst j
    have hh : B.conjTranspose = B := hHerm
    have hd : star (B i i) = B i i := by
      simpa only [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix (Fin 10) (Fin 10) ℂ => M i i) hh
    have hs : B i i + B i i = 0 := by
      calc
        B i i + B i i = star (B i i) + B i i := by rw [hd]
        _ = -B i i + B i i := by rw [hReal i i]
        _ = 0 := neg_add_cancel _
    have htwo : (2 : ℂ) * B i i = 0 := by simpa only [two_mul] using hs
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  · exact offDiagonal_eq_zero B hGauss i j hij

end
end RecognitionPhysics.Derivation.Foundation.MaxwellConstraintOffset
