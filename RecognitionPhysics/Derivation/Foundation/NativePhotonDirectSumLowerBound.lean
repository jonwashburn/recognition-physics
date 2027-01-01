import RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonDirectSumLowerBound
open NativePhotonUnboundedDirectSum
open scoped InnerProductSpace
set_option autoImplicit false

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem operator_lower_bound (A : ι → E →ₗ.[ℂ] E) (c : ℝ)
    (hA : ∀ i (u : (A i).domain), c * ‖(u : E)‖ ^ 2 ≤
      (inner ℂ (u : E) (A i u)).re)
    (ψ : (operator A).domain) :
    c * ‖(ψ : Carrier ι E)‖ ^ 2 ≤
      (inner ℂ (ψ : Carrier ι E) (operator A ψ)).re := by
  have hnorm : HasSum (fun i => ‖(ψ : Carrier ι E) i‖ ^ 2)
      (‖(ψ : Carrier ι E)‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (ψ : Carrier ι E)
  have himage := Complex.hasSum_re
    (lp.hasSum_inner (𝕜 := ℂ) (ψ : Carrier ι E) (operator A ψ))
  apply hasSum_le (fun i => ?_) (hnorm.mul_left c) himage
  exact hA i ⟨(ψ : Carrier ι E) i, component_mem A ψ i⟩

end RecognitionPhysics.Derivation.Foundation.NativePhotonDirectSumLowerBound
