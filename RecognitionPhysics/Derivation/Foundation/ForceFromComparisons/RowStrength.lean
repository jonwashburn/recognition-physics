import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

theorem row_strengths_sum_to_one {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) (hU : U * U.conjTranspose = 1)
    (i : n) : ∑ j, Complex.normSq (U i j) = 1 := by
  have h := congrFun (congrFun hU i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : (∑ j, (Complex.normSq (U i j) : ℂ)) = 1 := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]
  exact_mod_cast h2

theorem column_strengths_sum_to_one {n : Type} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ)
    (hU : U.conjTranspose * U = 1) (j : n) : ∑ i, Complex.normSq (U i j) = 1 := by
  have h := congrFun (congrFun hU j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : (∑ i, (Complex.normSq (U i j) : ℂ)) = 1 := by
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  exact_mod_cast h2

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
