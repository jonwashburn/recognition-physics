import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonGaussBoundedPerturbation

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonGaussDecomposedPerturbation
open RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
open RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonGaussBoundedPerturbation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem decomposedPerturb_commutator (A : E →ₗ.[ℂ] E)
    (S C D Q : E →L[ℂ] E) (hS : S = C + D)
    (hmem : ∀ x : A.domain, Q (x : E) ∈ A.domain)
    (hA : ∀ x : A.domain, A ⟨Q (x : E), hmem x⟩ = Q (A x))
    (hD : ∀ x : E, D (Q x) = Q (D x))
    (x : (boundedPerturb A S).domain) :
    boundedPerturb A S ⟨Q (x : E), hmem x⟩ =
      Q (boundedPerturb A S x) + (C.comp Q - Q.comp C) (x : E) := by
  subst S
  apply boundedPerturb_commutator A (C + D) Q (C.comp Q - Q.comp C) hmem hA
  intro y
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, map_add]
  rw [hD y]
  abel

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.ChainPhotonGaussDecomposedPerturbation
