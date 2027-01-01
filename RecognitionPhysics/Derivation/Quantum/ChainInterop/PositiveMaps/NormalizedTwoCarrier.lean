import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SmallCarrierPhase

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem positive_kernel_codimension_one_eq_pure {B : Type*}
    [Fintype B] [DecidableEq B] {R : Operator B} (hR : R.PosSemidef)
    (hk : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin R)) + 1 =
      Fintype.card B) : ∃ v : B → ℂ, R = pure v := by
  apply positive_range_one_eq_pure hR
  have hd := (Matrix.toEuclideanLin R).finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace] at hd
  omega

theorem PPT.rank_one_defects_common_product {B : Type*}
    [Fintype B] [DecidableEq B] (hd : Fintype.card B ≤ 3)
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (hp : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin
      (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) = 1)
    (hm : Module.finrank ℂ (LinearMap.range (Matrix.toEuclideanLin
      (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) = 1)
    (hnormal : (localBlock X 0 1)ᴴ * localBlock X 0 1 ≠
      localBlock X 0 1 * (localBlock X 0 1)ᴴ) : CommonProductRange X := by
  obtain ⟨hSp, hSm⟩ := hX.normalized_schur_positivities h0
  obtain ⟨x, hx⟩ := positive_range_one_eq_pure hSp hp
  obtain ⟨y, hy⟩ := positive_range_one_eq_pure hSm hm
  let M := localBlock X 0 1
  have hc : Mᴴ * M - M * Mᴴ = pure y - pure x := by
    rw [← hy, ← hx]
    exact (schur_complements_difference B M (localBlock X 1 1)).symm
  have hn : star x ⬝ᵥ x = star y ⬝ᵥ y := by
    have ht := schur_complements_trace B M (localBlock X 1 1)
    rw [hx, hy, trace_pure_eq, trace_pure_eq] at ht
    exact ht
  have hneq : pure x ≠ pure y := by
    intro he
    apply hnormal
    apply sub_eq_zero.mp
    rw [hc, he, sub_self]
  have hxy := equal_norm_distinct_pures_independent x y hn hneq
  obtain ⟨x', y', τ, hpx, hqy, hs⟩ := rank_one_phased_shift_small hd M x y hc hn hxy
  have hy' : y' ≠ 0 := by
    intro he
    have hzy : star y ⬝ᵥ y = 0 := by
      rw [← trace_pure_eq, ← hqy, he]
      simp [pure]
    have hy0 : y = 0 := dotProduct_star_self_eq_zero.mp hzy
    have hz := hxy 0 1 (by simp [hy0])
    exact one_ne_zero hz.2
  exact hX.rank_one_schur_shift_common_product h0 x' y' τ
    (hx.trans hpx.symm) (hy.trans hqy.symm) hy' hs

theorem PPT.normalized_card_two_common_product {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B] (hcard : Fintype.card B = 2)
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1) :
    CommonProductRange X := by
  by_cases hn : (localBlock X 0 1)ᴴ * localBlock X 0 1 =
      localBlock X 0 1 * (localBlock X 0 1)ᴴ
  · obtain ⟨u, v, hne, hr, ht⟩ := normal_block_common_product hX.1.1 h0 hn
    exact ⟨u, v, hne, ⟨_, hr⟩, ⟨_, ht⟩⟩
  by_cases hp : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) = 2
  · exact hX.full_schur_kernel_common_product h0 (Or.inl (hp.trans hcard.symm))
  by_cases hm : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) = 2
  · exact hX.full_schur_kernel_common_product h0 (Or.inr (hm.trans hcard.symm))
  have hdp := (Matrix.toEuclideanLin
    (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1)).finrank_range_add_finrank_ker
  have hdm := (Matrix.toEuclideanLin
    (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ)).finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace, hcard] at hdp hdm
  by_cases hd : Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) +
      Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) < 2
  · exact hX.small_schur_kernel_common_product h0 (by rwa [hcard])
  exact hX.rank_one_defects_common_product (by omega) h0 (by omega) (by omega) hn

theorem PPT.positive_corner_card_two_common_product {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B] (hcard : Fintype.card B = 2)
    {X : Bipartite (Fin 2) B} (hX : PPT X) (hA : (localBlock X 0 0).PosDef) :
    CommonProductRange X := by
  obtain ⟨S, T, hTS, hST, hnorm⟩ := positive_definite_whitening hA
  have hY := hX.local_congruence S
  have hy0 : localBlock (localCongruence S X) 0 0 = 1 := by
    rw [localBlock_congruence, hnorm]
  have hr := (hY.normalized_card_two_common_product hcard hy0).local_congruence T S hST
  simpa only [localCongruence_comp, hTS, localCongruence_one] using hr

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
