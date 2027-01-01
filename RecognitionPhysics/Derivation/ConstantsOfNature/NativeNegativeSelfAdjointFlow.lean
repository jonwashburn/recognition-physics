import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator

theorem unitaryFlow_negative_derivative {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (initial : A.domain) (t : ℝ) :
    HasDerivAt
      (fun s => NativeSelfAdjointFlowGroup.unitaryFlow A hA (-s) (initial : E))
      ((-Complex.I) • A
        ⟨NativeSelfAdjointFlowGroup.unitaryFlow A hA (-t) (initial : E),
          NativeSelfAdjointFlowDomain.unitaryFlow_mem_domain A hA (-t) initial⟩) t := by
  have hd := (NativeSelfAdjointFlowGenerator.unitaryFlow_derivative
    A hA (-t) initial).scomp t (hasDerivAt_neg t)
  rw [← NativeSelfAdjointFlowDomain.unitaryFlow_generator_commute
    A hA (-t) initial] at hd
  simpa only [Function.comp_def, neg_smul, one_smul] using hd

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator
