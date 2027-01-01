import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericConjugateSum

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericSiteTransport
open ChainPhotonOccupationGenericConjugateSum

theorem transport_site {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (U : E ≃ₗᵢ[ℂ] F) (K B T : F →L[ℂ] F) (C A : E →L[ℂ] E)
    (hT : ∀ y, T y = K y + B y)
    (hB : ∀ y, B y = U (A (U.symm y)))
    (hK : ∀ x, U.symm (K (U x)) = C x) (x : E) :
    U.symm (T (U x)) = C x + A x := by
  rw [hT, hB]
  exact conjugate_sum_apply U K C A x (hK x)

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonOccupationGenericSiteTransport
