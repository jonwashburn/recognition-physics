import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericConjugateSum

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericConjugateAction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem conjugate_action (U : E ≃ₗᵢ[ℂ] F) (A : E →L[ℂ] E) (B : F →L[ℂ] F)
    (h : B = U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (A.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)) (y : F) :
    B y = U (A (U.symm y)) := by
  subst B
  rfl

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericConjugateAction
