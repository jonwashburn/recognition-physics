import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.RankOneSchurRange
import Mathlib.LinearAlgebra.Matrix.DotProduct

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem trace_pure_mul {B : Type*} [Fintype B] (v : B → ℂ) (M : Operator B) :
    Matrix.trace (pure v * M) = star v ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.trace_mul_comm, pure, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
    dotProduct_comm]

theorem rank_one_commutator_first_moment {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x) :
    star y ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ (M *ᵥ x) := by
  have ht : Matrix.trace ((Mᴴ * M - M * Mᴴ) * M) = 0 := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_cycle Mᴴ M M, sub_self]
  rw [hc, Matrix.sub_mul, Matrix.trace_sub, trace_pure_mul, trace_pure_mul] at ht
  exact sub_eq_zero.mp ht

theorem conjugate_gram_kernel {B I : Type*} [Fintype B] [Fintype I]
    (V W : Matrix B I ℂ)
    (hg : Wᴴ * W = fun i j => star ((Vᴴ * V) i j))
    (a : I → ℂ) (ha : V *ᵥ a = 0) : W *ᵥ star a = 0 := by
  apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero W (star a)).mp
  have hv : (Vᴴ * V) *ᵥ a = 0 := by
    rw [← Matrix.mulVec_mulVec, ha, Matrix.mulVec_zero]
  rw [hg]
  ext i
  have hi := congrArg star (congrFun hv i)
  simpa only [Matrix.mulVec, dotProduct, star_sum, StarMul.star_mul, Pi.star_apply,
    Pi.zero_apply, star_zero, mul_comm] using hi

theorem shift_relation_of_swapped_dependence {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ) (a c : ℝ) (β δ : ℂ)
    (hne : a + c ≠ 0)
    (h1 : (a : ℂ) • (Mᴴ *ᵥ y) + β • x =
      (c : ℂ) • (M *ᵥ x) + δ • y)
    (h2 : (c : ℂ) • (Mᴴ *ᵥ y) + star δ • x =
      (a : ℂ) • (M *ᵥ x) + star β • y) :
    ∃ τ : ℂ, M *ᵥ x - τ • x = Mᴴ *ᵥ y - star τ • y := by
  let A : ℂ := ((a + c : ℝ) : ℂ)
  have hA : A ≠ 0 := by
    change ((a + c : ℝ) : ℂ) ≠ 0
    exact_mod_cast hne
  have hsA : star A = A := by simp [A]
  refine ⟨(β + star δ) / A, ?_⟩
  have hstar : star ((β + star δ) / A) = (star β + δ) / A := by
    simp only [star_div₀, star_add, star_star, hsA]
  rw [hstar]
  ext i
  have hi1 := congrFun h1 i
  have hi2 := congrFun h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi1 hi2
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  apply (mul_left_cancel₀ hA)
  have heA : A = (a : ℂ) + (c : ℂ) := by simp [A]
  field_simp [hA]
  rw [heA]
  linear_combination -hi1 - hi2

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
