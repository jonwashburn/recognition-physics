import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.NormalizedTwoCarrier
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.DimensionTransport

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem localRestriction_mulVec_equiv {A B C : Type*} [Fintype A]
    [Fintype B] [Fintype C] (e : C ≃ B) (X : Bipartite A B) (w : A × B → ℂ) :
    localRestriction id e X *ᵥ (w ∘ Prod.map id e) =
      (X *ᵥ w) ∘ Prod.map id e := by
  let f : A × C ≃ A × B := Equiv.prodCongr (Equiv.refl A) e
  change X.submatrix f f *ᵥ (w ∘ f) = (X *ᵥ w) ∘ f
  have hw : (w ∘ f) ∘ f.symm = w := by
    funext i
    exact congrArg w (f.apply_symm_apply i)
  rw [Matrix.submatrix_mulVec_equiv, hw]

theorem CommonProductRange.local_equiv {B C : Type*}
    [Fintype B] [Fintype C] {X : Bipartite (Fin 2) B}
    (hX : CommonProductRange X) (e : C ≃ B) :
    CommonProductRange (localRestriction id e X) := by
  obtain ⟨u, v, hne, ⟨w, hw⟩, ⟨z, hz⟩⟩ := hX
  refine ⟨u, v ∘ e, ?_, ⟨w ∘ Prod.map id e, ?_⟩, ⟨z ∘ Prod.map id e, ?_⟩⟩
  · intro he
    apply hne
    ext ⟨a,b⟩
    have h := congrFun he (a,e.symm b)
    simpa [productVector] using h
  · rw [localRestriction_mulVec_equiv, hw]
    rfl
  · change localRestriction id e (partialTransposeLeft X) *ᵥ
      (z ∘ Prod.map id e) = _
    rw [localRestriction_mulVec_equiv, hz]
    rfl

theorem PPT.normalized_card_three_common_product {B : Type*}
    [Fintype B] [DecidableEq B] (hcard : Fintype.card B = 3)
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1) :
    CommonProductRange X := by
  let e : B ≃ Fin 3 := Fintype.equivFinOfCardEq hcard
  let Y := localRestriction id e.symm X
  have hY : PPT Y := localRestriction_PPT id e.symm hX
  have hy0 : localBlock Y 0 0 = 1 := by
    ext i j
    change localBlock X 0 0 (e.symm i) (e.symm j) = (1 : Operator (Fin 3)) i j
    rw [h0]
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  have hr := (hY.normalized_common_product hy0).local_equiv e
  have heq : localRestriction id e Y = X := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [Y, localRestriction, Matrix.submatrix]
  rwa [heq] at hr

theorem PPT.normalized_subsingleton_common_product {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B] [Subsingleton B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1) :
    CommonProductRange X := by
  have hn : (localBlock X 0 1)ᴴ * localBlock X 0 1 =
      localBlock X 0 1 * (localBlock X 0 1)ᴴ := by
    ext i j
    have hj : j = i := Subsingleton.elim _ _
    subst j
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    have hk : k = i := Subsingleton.elim _ _
    subst k
    ring
  obtain ⟨u, v, hne, hr, ht⟩ := normal_block_common_product hX.1.1 h0 hn
  exact ⟨u, v, hne, ⟨_, hr⟩, ⟨_, ht⟩⟩

theorem PPT.normalized_small_common_product {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B] (hd : Fintype.card B ≤ 3)
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1) :
    CommonProductRange X := by
  have hpos := Fintype.card_pos (α := B)
  by_cases h1 : Fintype.card B = 1
  · letI : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact hX.normalized_subsingleton_common_product h0
  by_cases h2 : Fintype.card B = 2
  · exact hX.normalized_card_two_common_product h2 h0
  exact hX.normalized_card_three_common_product (by omega) h0

theorem PPT.positive_corner_small_common_product {B : Type*}
    [Fintype B] [DecidableEq B] [Nonempty B] (hd : Fintype.card B ≤ 3)
    {X : Bipartite (Fin 2) B} (hX : PPT X) (hA : (localBlock X 0 0).PosDef) :
    CommonProductRange X := by
  obtain ⟨S, T, hTS, hST, hnorm⟩ := positive_definite_whitening hA
  have hY := hX.local_congruence S
  have hy0 : localBlock (localCongruence S X) 0 0 = 1 := by
    rw [localBlock_congruence, hnorm]
  have hr := (hY.normalized_small_common_product hd hy0).local_congruence T S hST
  simpa only [localCongruence_comp, hTS, localCongruence_one] using hr

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
