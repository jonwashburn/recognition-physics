import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.Ring

namespace RecognitionPhysics.Derivation.Foundation.NativeReactivatedHilbertLift

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

noncomputable section

variable {m n H : Type*} [Fintype m] [Fintype n]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem gram_quadratic_identity (B : Matrix m n ℂ) (x : n → H) :
    (∑ i, inner ℂ (x i) (∑ j, (Bᴴ * B) i j • x j)) =
    ∑ k, inner ℂ (∑ i, B k i • x i) (∑ j, B k j • x j) := by
  classical
  calc
    (∑ i, inner ℂ (x i) (∑ j, (Bᴴ * B) i j • x j)) =
        ∑ i, ∑ j, ∑ k, (star (B k i) * B k j) * inner ℂ (x i) (x j) := by
      simp only [inner_sum, inner_smul_right, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Finset.sum_mul]
    _ = ∑ i, ∑ k, ∑ j, (star (B k i) * B k j) * inner ℂ (x i) (x j) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, (star (B k i) * B k j) * inner ℂ (x i) (x j) :=
      Finset.sum_comm
    _ = ∑ k, inner ℂ (∑ i, B k i • x i) (∑ j, B k j • x j) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      ring

theorem gram_quadratic_re_eq_sum_norm_sq (B : Matrix m n ℂ) (x : n → H) :
    (∑ i, inner ℂ (x i) (∑ j, (Bᴴ * B) i j • x j)).re =
      ∑ k, ‖∑ i, B k i • x i‖ ^ 2 := by
  rw [gram_quadratic_identity, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem gram_quadratic_nonneg (B : Matrix m n ℂ) (x : n → H) :
    0 ≤ (∑ i, inner ℂ (x i) (∑ j, (Bᴴ * B) i j • x j)).re := by
  rw [gram_quadratic_re_eq_sum_norm_sq]
  exact Finset.sum_nonneg fun k hk => sq_nonneg _

theorem posSemidef_hilbert_quadratic_nonneg {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (x : n → H) :
    0 ≤ (∑ i, inner ℂ (x i) (∑ j, A i j • x j)).re := by
  classical
  let B : Matrix n n ℂ := CFC.sqrt A
  have hB : B.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hfactor : Bᴴ * B = A := by
    rw [hB.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [← hfactor]
  exact gram_quadratic_nonneg B x

end
end RecognitionPhysics.Derivation.Foundation.NativeReactivatedHilbertLift
