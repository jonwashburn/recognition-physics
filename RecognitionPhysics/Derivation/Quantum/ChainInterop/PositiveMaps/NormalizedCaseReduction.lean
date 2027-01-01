import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SchurKernelBoundary

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def CommonProductRange {B : Type*} [Fintype B]
    (X : Bipartite (Fin 2) B) : Prop :=
  ∃ u : Fin 2 → ℂ, ∃ v : B → ℂ,
    productVector u v ≠ 0 ∧
    (∃ w, X *ᵥ w = productVector u v) ∧
    (∃ w, partialTransposeLeft X *ᵥ w = productVector (star u) v)

def NormalizedProductRangeTarget : Prop :=
  ∀ X : Bipartite (Fin 2) (Fin 3), PPT X → localBlock X 0 0 = 1 → CommonProductRange X

def RankTwoKernelProductRangeTarget : Prop :=
  ∀ X : Bipartite (Fin 2) (Fin 3), PPT X → localBlock X 0 0 = 1 →
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) = 2 →
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) = 2 →
    (localBlock X 0 1)ᴴ * localBlock X 0 1 ≠
      localBlock X 0 1 * (localBlock X 0 1)ᴴ → CommonProductRange X

theorem normalized_product_range_iff_rank_two_kernel :
    NormalizedProductRangeTarget ↔ RankTwoKernelProductRangeTarget := by
  constructor
  · intro h X hX h0 _ _ _
    exact h X hX h0
  · intro h X hX h0
    by_cases hn : (localBlock X 0 1)ᴴ * localBlock X 0 1 =
        localBlock X 0 1 * (localBlock X 0 1)ᴴ
    · obtain ⟨u, v, hne, hr, ht⟩ := normal_block_common_product hX.1.1 h0 hn
      exact ⟨u, v, hne, ⟨_, hr⟩, ⟨_, ht⟩⟩
    by_cases hp : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) = 3
    · apply hX.full_schur_kernel_common_product h0
      exact Or.inl (by simpa using hp)
    by_cases hm : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) = 3
    · apply hX.full_schur_kernel_common_product h0
      exact Or.inr (by simpa using hm)
    by_cases hd : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) +
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) ≤ 3
    · exact hX.schur_kernel_sum_le_three_common_product h0 hd
    have hp_le : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) ≤ 3 := by
      have hb := Submodule.finrank_le (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1)))
      simpa only [finrank_euclideanSpace, Fintype.card_fin] using hb
    have hm_le : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) ≤ 3 := by
      have hb := Submodule.finrank_le (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ)))
      simpa only [finrank_euclideanSpace, Fintype.card_fin] using hb
    exact h X hX h0 (by omega) (by omega) hn

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
