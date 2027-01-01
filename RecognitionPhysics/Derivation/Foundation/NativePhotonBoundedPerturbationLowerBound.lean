import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonBoundedPerturbationLowerBound

open NativePhotonCoupledOperator
open scoped InnerProductSpace
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]

theorem boundedPerturb_lower_bound
    (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) (cA cV : ℝ)
    (hA : ∀ u : A.domain, cA * ‖(u : E)‖ ^ 2 ≤
      (inner ℂ (u : E) (A u)).re)
    (hV : ∀ u : E, cV * ‖u‖ ^ 2 ≤ (inner ℂ u (V u)).re)
    (u : (boundedPerturb A V).domain) :
    (cA + cV) * ‖(u : E)‖ ^ 2 ≤
      (inner ℂ (u : E) (boundedPerturb A V u)).re := by
  rw [boundedPerturb_apply, inner_add_right, Complex.add_re, add_mul]
  exact add_le_add (hA u) (hV (u : E))

end RecognitionPhysics.Derivation.Foundation.NativePhotonBoundedPerturbationLowerBound
