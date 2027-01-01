import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

open Quaternion

def heldPairColumn (h : ℍ[ℝ]) : Matrix (Fin 2) (Fin 1) ℍ[ℝ] := Matrix.of ![![0], ![h]]

theorem pair_turns_fixing_held_pair (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (h : ℍ[ℝ]) (hh : h ≠ 0) :
    M * heldPairColumn h = heldPairColumn h ↔ M 0 1 = 0 ∧ M 1 1 = 1 := by
  constructor
  · intro hM
    have e0 : M 0 1 * h = 0 := by
      have := congrFun (congrFun hM 0) 0
      simpa [heldPairColumn, Matrix.mul_apply, Fin.sum_univ_two] using this
    have e1 : M 1 1 * h = h := by
      have := congrFun (congrFun hM 1) 0
      simpa [heldPairColumn, Matrix.mul_apply, Fin.sum_univ_two] using this
    refine ⟨(mul_eq_zero.mp e0).resolve_right hh, ?_⟩
    have e2 : M 1 1 * h = 1 * h := by rw [e1, one_mul]
    exact mul_right_cancel₀ hh e2
  · rintro ⟨h01, h11⟩
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [heldPairColumn, Matrix.mul_apply, Fin.sum_univ_two, h01, h11]

theorem unitary_turn_fixing_held_pair_is_one_hand (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (h : ℍ[ℝ]) (hh : h ≠ 0)
    (hU : M * M.conjTranspose = 1) (hM : M * heldPairColumn h = heldPairColumn h) :
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 1 = 1 := by
  obtain ⟨h01, h11⟩ := (pair_turns_fixing_held_pair M h hh).mp hM
  refine ⟨h01, ?_, h11⟩
  have e := congrFun (congrFun hU 1) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h11] using e

theorem still_turn_is_pair_turn_times_shared (w : ℍ[ℝ]) (hw : w ≠ 0) :
    Matrix.diagonal ![w, w⁻¹] * Matrix.diagonal ![w, w] = Matrix.diagonal ![w * w, 1] := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp [inv_mul_cancel₀ hw]

theorem column_part_times_shared_is_light (w : ℍ[ℝ]) (hw : w ≠ 0) :
    Matrix.diagonal ![w ^ (3 : ℤ), w ^ (-3 : ℤ)] * Matrix.diagonal ![w ^ (3 : ℤ), w ^ (3 : ℤ)] =
      Matrix.diagonal ![w ^ (6 : ℤ), w ^ (0 : ℤ)] := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · show w ^ (3 : ℤ) * w ^ (3 : ℤ) = w ^ (6 : ℤ)
    rw [← zpow_add₀ hw]; norm_num
  · show w ^ (-3 : ℤ) * w ^ (3 : ℤ) = w ^ (0 : ℤ)
    rw [← zpow_add₀ hw]; norm_num

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
