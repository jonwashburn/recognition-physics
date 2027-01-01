import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointBoundedIntertwiner
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointCommutingBaseConservation

open NativeSelfAdjointBoundedIntertwiner NativeSelfAdjointFlowGroup
open NativeSelfAdjointFlowDomain NativePhotonCoupledOperator
open scoped InnerProductSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem interaction_commutes_boundedPerturb
    (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain)
    (hcomm : ∀ x : A.domain, A ⟨V (x : E), hdom x⟩ = V (A x))
    (x : A.domain) :
    boundedPerturb A V ⟨V (x : E), hdom x⟩ = V (boundedPerturb A V x) := by
  change A ⟨V (x : E), hdom x⟩ + V (V (x : E)) = V (A x + V (x : E))
  rw [hcomm, map_add]

theorem base_action_under_perturbed_flow
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain)
    (hcomm : ∀ x : A.domain, A ⟨V (x : E), hdom x⟩ = V (A x))
    (t : ℝ) (x : A.domain) :
    A ⟨unitaryFlow (boundedPerturb A V)
        (boundedPerturb_isSelfAdjoint A hA V
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)) t (x : E),
      unitaryFlow_mem_domain (boundedPerturb A V)
        (boundedPerturb_isSelfAdjoint A hA V
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)) t x⟩ =
      unitaryFlow (boundedPerturb A V)
        (boundedPerturb_isSelfAdjoint A hA V
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)) t (A x) := by
  let B := boundedPerturb A V
  have hB : IsSelfAdjoint B := boundedPerturb_isSelfAdjoint A hA V
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)
  have hg := unitaryFlow_generator_commute B hB t x
  have hv := unitaryFlow_intertwines B B hB hB V hdom
    (interaction_commutes_boundedPerturb A V hdom hcomm) t (x : E)
  change A ⟨unitaryFlow B hB t (x : E), unitaryFlow_mem_domain B hB t x⟩ +
    V (unitaryFlow B hB t (x : E)) = unitaryFlow B hB t (A x + V (x : E)) at hg
  rw [map_add, hv] at hg
  exact add_right_cancel hg

theorem base_action_norm_under_perturbed_flow
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain)
    (hcomm : ∀ x : A.domain, A ⟨V (x : E), hdom x⟩ = V (A x))
    (t : ℝ) (x : A.domain) :
    ‖A ⟨unitaryFlow (boundedPerturb A V)
        (boundedPerturb_isSelfAdjoint A hA V
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)) t (x : E),
      unitaryFlow_mem_domain (boundedPerturb A V)
        (boundedPerturb_isSelfAdjoint A hA V
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)) t x⟩‖ = ‖A x‖ := by
  rw [base_action_under_perturbed_flow A hA V hV hdom hcomm t x,
    LinearIsometryEquiv.norm_map]

theorem base_expectation_under_perturbed_flow
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain)
    (hcomm : ∀ x : A.domain, A ⟨V (x : E), hdom x⟩ = V (A x))
    (t : ℝ) (x : A.domain) :
    inner ℂ (unitaryFlow (boundedPerturb A V)
        (boundedPerturb_isSelfAdjoint A hA V
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)) t (x : E))
      (A ⟨unitaryFlow (boundedPerturb A V)
        (boundedPerturb_isSelfAdjoint A hA V
          (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)) t (x : E),
        unitaryFlow_mem_domain (boundedPerturb A V)
          (boundedPerturb_isSelfAdjoint A hA V
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)) t x⟩) =
      inner ℂ (x : E) (A x) := by
  rw [base_action_under_perturbed_flow A hA V hV hdom hcomm t x,
    LinearIsometryEquiv.inner_map_map]

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointCommutingBaseConservation
