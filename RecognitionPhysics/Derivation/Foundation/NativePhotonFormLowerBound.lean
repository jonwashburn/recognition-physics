import RecognitionPhysics.Derivation.Foundation.NativePhotonBoundedPerturbationLowerBound

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFormLowerBound

open NativePhotonCoupledOperator
open scoped InnerProductSpace
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E]

def LowerBound (A : E →ₗ.[ℂ] E) (c : ℝ) : Prop :=
  ∀ u : A.domain, c * ‖(u : E)‖ ^ 2 ≤
    (inner ℂ (u : E) (A u)).re

theorem boundedPerturb_lowerBound
    (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) (cA cV : ℝ)
    (hA : LowerBound A cA)
    (hV : ∀ u : E, cV * ‖u‖ ^ 2 ≤ (inner ℂ u (V u)).re) :
    LowerBound (boundedPerturb A V) (cA + cV) :=
  NativePhotonBoundedPerturbationLowerBound.boundedPerturb_lower_bound
    A V cA cV hA hV

end RecognitionPhysics.Derivation.Foundation.NativePhotonFormLowerBound
