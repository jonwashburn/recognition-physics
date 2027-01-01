import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonGaussBoundedPerturbation
open RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem boundedPerturb_commutator (A : E →ₗ.[ℂ] E) (V Q K : E →L[ℂ] E)
    (hmem : ∀ x : A.domain, Q (x : E) ∈ A.domain)
    (hA : ∀ x : A.domain, A ⟨Q (x : E), hmem x⟩ = Q (A x))
    (hV : ∀ x : E, V (Q x) = Q (V x) + K x)
    (x : (boundedPerturb A V).domain) :
    (boundedPerturb A V) ⟨Q (x : E), hmem x⟩ =
      Q (boundedPerturb A V x) + K (x : E) := by
  rw [boundedPerturb_apply, boundedPerturb_apply, hA, hV, map_add]
  abel

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonGaussBoundedPerturbation
