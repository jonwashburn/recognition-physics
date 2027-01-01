import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.RankOnePositive

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem rank_two_schur_shift : RankTwoSchurShiftTarget := by
  intro X hX h0 hplus hminus hnormal
  obtain ⟨hSp, hSm⟩ := hX.normalized_schur_positivities h0
  obtain ⟨x, hp⟩ := positive_three_kernel_two_eq_pure hSp hplus
  obtain ⟨y, hm⟩ := positive_three_kernel_two_eq_pure hSm hminus
  let M := localBlock X 0 1
  have hc : Mᴴ * M - M * Mᴴ = pure y - pure x := by
    rw [← hm, ← hp]
    exact (schur_complements_difference (Fin 3) M (localBlock X 1 1)).symm
  have hn : star x ⬝ᵥ x = star y ⬝ᵥ y := by
    have ht := schur_complements_trace (Fin 3) M (localBlock X 1 1)
    rw [hp, hm, trace_pure_eq, trace_pure_eq] at ht
    exact ht
  have hneq : pure x ≠ pure y := by
    intro he
    apply hnormal
    apply sub_eq_zero.mp
    rw [hc, he, sub_self]
  have hxy := equal_norm_distinct_pures_independent x y hn hneq
  have hy : y ≠ 0 := by
    intro he
    have hz := hxy 0 1 (by simp [he])
    exact one_ne_zero hz.2
  obtain ⟨x', y', τ, hpx, hqy, hs⟩ := rank_one_phased_shift M x y hc hn hxy
  have hy' : y' ≠ 0 := by
    intro he
    have hz : Matrix.trace (pure y) = 0 := by
      rw [← hqy, he]
      simp [pure]
    rw [trace_pure_eq] at hz
    exact hy (dotProduct_star_self_eq_zero.mp hz)
  exact ⟨x', y', τ, hp.trans hpx.symm, hm.trans hqy.symm, hy', hs⟩

theorem normalized_product_range : NormalizedProductRangeTarget :=
  normalized_product_range_of_rank_two_schur_shift rank_two_schur_shift

theorem rank_two_kernel_product_range : RankTwoKernelProductRangeTarget :=
  normalized_product_range_iff_rank_two_kernel.mp normalized_product_range

theorem PPT.normalized_common_product {X : Bipartite (Fin 2) (Fin 3)}
    (hX : PPT X) (h0 : localBlock X 0 0 = 1) : CommonProductRange X :=
  normalized_product_range X hX h0

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
