import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.RowStrength

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

noncomputable section

def mixingTurn {n : Type} [Fintype n] [DecidableEq n] (Yu Yd : Matrix n n ℂ) : Matrix n n ℂ :=
  star ((Matrix.isHermitian_mul_conjTranspose_self Yu).eigenvectorUnitary : Matrix n n ℂ) *
    ((Matrix.isHermitian_mul_conjTranspose_self Yd).eigenvectorUnitary : Matrix n n ℂ)

theorem mixingTurn_unitary {n : Type} [Fintype n] [DecidableEq n] (Yu Yd : Matrix n n ℂ) :
    mixingTurn Yu Yd * (mixingTurn Yu Yd).conjTranspose = 1 := by
  have hmem : mixingTurn Yu Yd ∈ Matrix.unitaryGroup n ℂ := by
    unfold mixingTurn
    exact Submonoid.mul_mem _ (Unitary.star_mem (SetLike.coe_mem _)) (SetLike.coe_mem _)
  have h := Matrix.mem_unitaryGroup_iff.mp hmem
  rwa [Matrix.star_eq_conjTranspose] at h

theorem mixing_row_strengths_sum_to_one {n : Type} [Fintype n] [DecidableEq n] (Yu Yd : Matrix n n ℂ) (i : n) :
    ∑ j, Complex.normSq (mixingTurn Yu Yd i j) = 1 :=
  row_strengths_sum_to_one _ (mixingTurn_unitary Yu Yd) i

theorem mixing_column_strengths_sum_to_one {n : Type} [Fintype n] [DecidableEq n] (Yu Yd : Matrix n n ℂ) (j : n) :
    ∑ i, Complex.normSq (mixingTurn Yu Yd i j) = 1 := by
  have hmem : mixingTurn Yu Yd ∈ Matrix.unitaryGroup n ℂ := by
    unfold mixingTurn
    exact Submonoid.mul_mem _ (Unitary.star_mem (SetLike.coe_mem _)) (SetLike.coe_mem _)
  have h := Matrix.mem_unitaryGroup_iff'.mp hmem
  rw [Matrix.star_eq_conjTranspose] at h
  exact column_strengths_sum_to_one _ h j

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
