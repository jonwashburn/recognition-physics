import RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPosting

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonDirectSumHopping

variable {ι E κ : Type*} [DecidableEq ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem operator_hopping_isSelfAdjoint
    (A : ι → E →ₗ.[ℂ] E) (hA : ∀ i, IsSelfAdjoint (A i))
    (shift : κ → ι ≃ ι) (U : κ → ι → E ≃ₗᵢ[ℂ] E) (weight : κ → ℝ) :
    IsSelfAdjoint (NativePhotonCoupledOperator.boundedPerturb
      (NativePhotonUnboundedDirectSum.operator A)
      (NativePhotonSpatialPosting.hopping shift U weight)) :=
  NativePhotonCoupledOperator.boundedPerturb_isSelfAdjoint
    (NativePhotonUnboundedDirectSum.operator A)
    (NativePhotonUnboundedDirectSum.operator_isSelfAdjoint A hA)
    (NativePhotonSpatialPosting.hopping shift U weight)
    (NativePhotonSpatialPosting.hopping_symmetric shift U weight)

end RecognitionPhysics.Derivation.Foundation.NativePhotonDirectSumHopping
