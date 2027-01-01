import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericIntertwining

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericConjugateSum

theorem conjugate_sum_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : E ≃ₗᵢ[ℂ] F) (K : F →L[ℂ] F) (C B : E →L[ℂ] E)
    (x : E) (h : U.symm (K (U x)) = C x) :
    U.symm (K (U x) + U (B (U.symm (U x)))) = C x + B x := by
  simp only [map_add, LinearIsometryEquiv.symm_apply_apply, h]

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericConjugateSum
