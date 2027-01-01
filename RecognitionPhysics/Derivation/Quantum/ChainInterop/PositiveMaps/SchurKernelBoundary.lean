import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SchurKernelGenerators
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem matrix_zero_of_full_euclidean_kernel {B : Type*}
    [Fintype B] [DecidableEq B] (M : Operator B)
    (hd : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin M)) = Fintype.card B) :
    M = 0 := by
  have ht : LinearMap.ker (Matrix.toEuclideanLin M) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa only [finrank_euclideanSpace] using hd)
  have he : Matrix.toEuclideanLin M = 0 := LinearMap.ker_eq_top.mp ht
  apply Matrix.toEuclideanLin.injective
  simpa only [map_zero] using he

theorem PPT.normalized_schur_zero_iff {B : Type*}
    [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1) :
    (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1 = 0) ↔
    (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ = 0) := by
  obtain ⟨hp, hm⟩ := hX.normalized_schur_positivities h0
  have ht := schur_complements_trace B (localBlock X 0 1) (localBlock X 1 1)
  constructor
  · intro h
    apply hm.trace_eq_zero_iff.mp
    rw [← ht, h, Matrix.trace_zero]
  · intro h
    apply hp.trace_eq_zero_iff.mp
    rw [ht, h, Matrix.trace_zero]

theorem PPT.full_schur_kernel_common_product {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (hd : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) = Fintype.card B ∨
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) = Fintype.card B) :
    ∃ u : Fin 2 → ℂ, ∃ v : B → ℂ,
      productVector u v ≠ 0 ∧
      (∃ w, X *ᵥ w = productVector u v) ∧
      (∃ w, partialTransposeLeft X *ᵥ w = productVector (star u) v) := by
  have hz : localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1 = 0 := by
    rcases hd with hd | hd
    · exact matrix_zero_of_full_euclidean_kernel _ hd
    · exact (hX.normalized_schur_zero_iff h0).mpr
        (matrix_zero_of_full_euclidean_kernel _ hd)
  have hz' := (hX.normalized_schur_zero_iff h0).mp hz
  have hn : (localBlock X 0 1)ᴴ * localBlock X 0 1 =
      localBlock X 0 1 * (localBlock X 0 1)ᴴ :=
    (sub_eq_zero.mp hz).symm.trans (sub_eq_zero.mp hz')
  obtain ⟨u, v, hne, hr, ht⟩ := normal_block_common_product hX.1.1 h0 hn
  exact ⟨u, v, hne, ⟨_, hr⟩, ⟨_, ht⟩⟩

theorem PPT.schur_kernel_sum_le_three_common_product
    {X : Bipartite (Fin 2) (Fin 3)} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (hd : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) +
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
        (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) ≤ 3) :
    ∃ u : Fin 2 → ℂ, ∃ v : Fin 3 → ℂ,
      productVector u v ≠ 0 ∧
      (∃ w, X *ᵥ w = productVector u v) ∧
      (∃ w, partialTransposeLeft X *ᵥ w = productVector (star u) v) := by
  by_cases hp : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) = 3
  · apply hX.full_schur_kernel_common_product h0
    exact Or.inl (by simpa using hp)
  by_cases hm : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) = 3
  · apply hX.full_schur_kernel_common_product h0
    exact Or.inr (by simpa using hm)
  by_cases hp1 : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) ≤ 1
  · exact hX.schur_kernel_one_two_common_product h0 hp1 (by omega)
  · exact hX.schur_kernel_two_one_common_product h0 (by omega) (by omega)

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
