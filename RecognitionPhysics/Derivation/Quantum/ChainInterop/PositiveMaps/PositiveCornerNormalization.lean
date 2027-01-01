import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.LocalCongruence

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem positive_definite_whitening {B : Type*} [Fintype B] [DecidableEq B]
    {A : Operator B} (hA : A.PosDef) :
    ∃ S T : Operator B, T * S = 1 ∧ S * T = 1 ∧ S * A * Sᴴ = 1 := by
  have hu : IsUnit (CFC.sqrt A) :=
    (CFC.isUnit_sqrt_iff A hA.posSemidef.nonneg).mpr hA.isUnit
  letI := hu.invertible
  have hinv : ((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹ :=
    (CFC.sqrt_nonneg A).posSemidef.isHermitian.inv
  refine ⟨(CFC.sqrt A)⁻¹, CFC.sqrt A,
    Matrix.mul_inv_of_invertible _, Matrix.inv_mul_of_invertible _, ?_⟩
  calc
    _ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt A)⁻¹ := by
      rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg, hinv]
    _ = 1 := by
      rw [← Matrix.mul_assoc, Matrix.inv_mul_of_invertible, Matrix.one_mul,
        Matrix.mul_inv_of_invertible]

theorem PPT.positive_corner_common_product {X : Bipartite (Fin 2) (Fin 3)}
    (hX : PPT X) (hA : (localBlock X 0 0).PosDef) : CommonProductRange X := by
  obtain ⟨S, T, hTS, hST, hnorm⟩ := positive_definite_whitening hA
  have hY := hX.local_congruence S
  have hy0 : localBlock (localCongruence S X) 0 0 = 1 := by
    rw [localBlock_congruence, hnorm]
  have hr := (hY.normalized_common_product hy0).local_congruence T S hST
  simpa only [localCongruence_comp, hTS, localCongruence_one] using hr

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
