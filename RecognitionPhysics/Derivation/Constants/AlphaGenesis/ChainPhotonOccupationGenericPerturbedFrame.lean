import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericPerturbedFrame
open RecognitionPhysics.Derivation.Foundation NativePhotonCoupledOperator
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem perturbed_frame (U : E ≃ₗᵢ[ℂ] F) (A : F →ₗ.[ℂ] F)
    (V : F →L[ℂ] F) (x : A.domain) (core other : E)
    (hcore : A x = U core) (hother : U.symm (V (x : F)) = other) :
    U.symm (boundedPerturb A V x) = core + other := by
  rw [boundedPerturb_apply, map_add, hcore, LinearIsometryEquiv.symm_apply_apply, hother]

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericPerturbedFrame
