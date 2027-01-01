import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ConjugateGram

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem rank_one_commutator_second_moment {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x) :
    star y ⬝ᵥ ((Mᴴ * M + M * Mᴴ) *ᵥ y) =
      star x ⬝ᵥ ((Mᴴ * M + M * Mᴴ) *ᵥ x) := by
  have hs : Matrix.trace ((Mᴴ * M) * (Mᴴ * M)) =
      Matrix.trace ((M * Mᴴ) * (M * Mᴴ)) := by
    calc
      _ = Matrix.trace ((Mᴴ * (M * Mᴴ)) * M) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_cycle]
  have ht : Matrix.trace ((Mᴴ * M - M * Mᴴ) * (Mᴴ * M + M * Mᴴ)) = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_mul_comm (Mᴴ * M) (M * Mᴴ)]
    linear_combination hs
  rw [hc, Matrix.sub_mul, Matrix.trace_sub, trace_pure_mul, trace_pure_mul] at ht
  exact sub_eq_zero.mp ht

theorem rank_one_commutator_quadratic_balance {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y) :
    star x ⬝ᵥ ((Mᴴ * M - M * Mᴴ) *ᵥ x) +
      star y ⬝ᵥ ((Mᴴ * M - M * Mᴴ) *ᵥ y) = 0 := by
  have hp : Complex.normSq (star y ⬝ᵥ x) = Complex.normSq (star x ⬝ᵥ y) := by
    rw [Matrix.star_dotProduct y x]
    exact Complex.normSq_conj _
  rw [hc, Matrix.sub_mulVec, Matrix.sub_mulVec, dotProduct_sub, dotProduct_sub,
    pure_quadratic, pure_quadratic, pure_quadratic, pure_quadratic, hn, hp]
  ring

theorem adjoint_mul_quadratic {B I : Type*} [Fintype B] [Fintype I]
    (M : Matrix B I ℂ) (z : I → ℂ) :
    star z ⬝ᵥ ((Mᴴ * M) *ᵥ z) = star (M *ᵥ z) ⬝ᵥ (M *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec]
  have hv : star z ᵥ* Mᴴ = star (M *ᵥ z) := by
    simpa only [star_star] using Matrix.vecMul_conjTranspose M (star z)
  rw [hv]

theorem rank_one_commutator_norm_balance {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y) :
    star (Mᴴ *ᵥ y) ⬝ᵥ (Mᴴ *ᵥ y) = star (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  have hs := rank_one_commutator_second_moment M x y hc
  have hb := rank_one_commutator_quadratic_balance M x y hc hn
  simp only [Matrix.add_mulVec, dotProduct_add] at hs
  simp only [Matrix.sub_mulVec, dotProduct_sub] at hb
  have hq : star y ⬝ᵥ ((M * Mᴴ) *ᵥ y) = star x ⬝ᵥ ((Mᴴ * M) *ᵥ x) := by
    linear_combination hs / 2 - hb / 2
  rw [adjoint_mul_quadratic M x] at hq
  have hy := adjoint_mul_quadratic Mᴴ y
  simp only [Matrix.conjTranspose_conjTranspose] at hy
  exact hy.symm.trans hq

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
