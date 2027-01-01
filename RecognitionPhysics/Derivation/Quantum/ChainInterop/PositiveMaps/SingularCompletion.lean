import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SpectralSupport

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem PPT.leading_corner_ne_zero {B : Type*} [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (hne : X ≠ 0)
    (hc : ∀ x, localBlock X 0 0 *ᵥ x = 0 → localBlock X 1 1 *ᵥ x = 0) :
    localBlock X 0 0 ≠ 0 := by
  intro hz
  have h := hX.mul_localRightMatrix_zero_of_corner hc (1 : Operator B) (by
    rw [hz, Matrix.zero_mul])
  apply hne
  simpa only [localRightMatrix_one, Matrix.mul_one] using h

theorem singular_support_compression : SingularSupportCompressionTarget := by
  intro n _ X hX hne hc
  have hA : (localBlock X 0 0).PosSemidef := hX.1.submatrix (fun i => (0,i))
  obtain ⟨r, hrn, hrpos, U, hU, hsupp, hpos⟩ := positive_spectral_support hA
  refine ⟨r, hrpos (hX.leading_corner_ne_zero hne hc), ?_, U, hU, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using hrn
  · exact hX.support_reconstruction hc U hsupp
  · simpa only [localBlock_congruence, Matrix.conjTranspose_conjTranspose] using hpos

theorem PPT.small_common_product (n : ℕ) (hd : n ≤ 3)
    {X : Bipartite (Fin 2) (Fin n)} (hX : PPT X) (hne : X ≠ 0) :
    CommonProductRange X :=
  hX.small_common_product_of_support_compression singular_support_compression n hd hne

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
