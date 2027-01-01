import RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPosting

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialCommutator

open NativePhotonUnboundedDirectSum NativePhotonSpatialPosting
open scoped BigOperators

variable {ι E κ : Type*} [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [Fintype κ]

theorem hopping_field_response
    (shift : κ → ι ≃ ι) (unitary : κ → ι → E ≃ₗᵢ[ℂ] E)
    (weight : κ → ℝ)
    (F : Carrier ι E →ₗ[ℂ] Carrier ι E) (ψ : Carrier ι E) :
    hopping shift unitary weight (F ψ) - F (hopping shift unitary weight ψ) =
      ∑ d : κ, (weight d : ℂ) •
        ((posting (shift d) (unitary d) (F ψ) -
            F (posting (shift d) (unitary d) ψ)) +
          ((posting (shift d) (unitary d)).symm (F ψ) -
            F ((posting (shift d) (unitary d)).symm ψ))) := by
  simp only [hopping_apply, map_sum, map_smul, map_add,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rw [← smul_sub]
  congr 1
  abel

end RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialCommutator
