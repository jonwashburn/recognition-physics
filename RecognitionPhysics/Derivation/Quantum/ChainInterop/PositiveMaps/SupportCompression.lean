import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SmallCarrierRange

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def SingularSupportCompressionTarget : Prop :=
  ∀ n : ℕ, n ≤ 3 → ∀ X : Bipartite (Fin 2) (Fin n), PPT X → X ≠ 0 →
    (∀ x, localBlock X 0 0 *ᵥ x = 0 → localBlock X 1 1 *ᵥ x = 0) →
    ∃ r : ℕ, 0 < r ∧ r ≤ n ∧ ∃ U : Matrix (Fin n) (Fin r) ℂ,
      Uᴴ * U = 1 ∧
      X = localCongruence U (localCongruence Uᴴ X) ∧
      (localBlock (localCongruence Uᴴ X) 0 0).PosDef

theorem PPT.common_corner_kernel {B : Type*} [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X)
    (hc : ∀ x, localBlock X 0 0 *ᵥ x = 0 → localBlock X 1 1 *ᵥ x = 0)
    (a : Fin 2) (x : B → ℂ) (hx : localBlock X 0 0 *ᵥ x = 0) :
    X *ᵥ localLift a x = 0 := by
  fin_cases a
  · exact positive_block_kernel hX.1 0 x hx
  · exact positive_block_kernel hX.1 1 x (hc x hx)

theorem PPT.common_corner_kernel_of_no_common_product {B : Type*}
    [Fintype B] [DecidableEq B] {X : Bipartite (Fin 2) B} (hX : PPT X)
    (hno : ¬CommonProductRange X) (a : Fin 2) (x : B → ℂ)
    (hx : localBlock X 0 0 *ᵥ x = 0) : X *ᵥ localLift a x = 0 := by
  apply hX.common_corner_kernel ?_ a x hx
  intro y hy
  by_contra hc
  obtain ⟨u, v, hne, hr, ht⟩ := hX.singular_common_product y hy hc
  exact hno ⟨u, v, hne, ⟨_, hr⟩, ⟨_, ht⟩⟩

theorem PPT.small_common_product_of_support_compression
    (hcompression : SingularSupportCompressionTarget) (n : ℕ) (hd : n ≤ 3)
    {X : Bipartite (Fin 2) (Fin n)} (hX : PPT X) (hneX : X ≠ 0) :
    CommonProductRange X := by
  by_cases hs : ∃ x, localBlock X 0 0 *ᵥ x = 0 ∧ localBlock X 1 1 *ᵥ x ≠ 0
  · obtain ⟨x, hx, hc⟩ := hs
    obtain ⟨u, v, hne, hr, ht⟩ := hX.singular_common_product x hx hc
    exact ⟨u, v, hne, ⟨_, hr⟩, ⟨_, ht⟩⟩
  have hk : ∀ x, localBlock X 0 0 *ᵥ x = 0 → localBlock X 1 1 *ᵥ x = 0 := by
    intro x hx
    by_contra hc
    exact hs ⟨x, hx, hc⟩
  obtain ⟨r, hr, hrn, U, hU, heq, hpos⟩ := hcompression n hd X hX hneX hk
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hY := hX.local_congruence Uᴴ
  have hprod := hY.positive_corner_small_common_product (by simpa using le_trans hrn hd) hpos
  have hout := hprod.local_congruence U Uᴴ hU
  rwa [← heq] at hout

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
