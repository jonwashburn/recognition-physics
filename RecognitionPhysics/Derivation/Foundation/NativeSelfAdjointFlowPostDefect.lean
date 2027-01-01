import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator
import Mathlib.Analysis.Calculus.Deriv.Inverse

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowPostDefect

open NativeSelfAdjointFlowGroup NativeSelfAdjointFlowGenerator Filter
open scoped Topology
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem post_defect_hasDerivAt_zero
    (A B : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : E →L[ℂ] E) (x : B.domain) (y : A.domain) :
    HasDerivAt (fun t : ℝ => unitaryFlow A hA t (y : E) -
      J (unitaryFlow B hB t (x : E)))
      (Complex.I • (A y - J (B x))) 0 := by
  have hy : HasDerivAt (fun t : ℝ => unitaryFlow A hA t (y : E))
      (Complex.I • A y) 0 := by
    simpa only [unitaryFlow_zero] using unitaryFlow_derivative A hA 0 y
  have hx : HasDerivAt (fun t : ℝ => unitaryFlow B hB t (x : E))
      (Complex.I • B x) 0 := by
    simpa only [unitaryFlow_zero] using unitaryFlow_derivative B hB 0 x
  have hj := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hx
  change HasDerivAt (fun t : ℝ => J (unitaryFlow B hB t (x : E)))
    (J (Complex.I • B x)) 0 at hj
  simpa only [map_smul, ← smul_sub] using hy.sub hj

theorem post_flow_eventually_ne
    (A B : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (J : E →L[ℂ] E) (x : B.domain) (y : A.domain)
    (hy : (y : E) = J (x : E)) (hne : A y ≠ J (B x)) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0,
      unitaryFlow A hA t (J (x : E)) ≠ J (unitaryFlow B hB t (x : E)) := by
  have hd := post_defect_hasDerivAt_zero A B hA hB J x y
  have he : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      unitaryFlow A hA t (y : E) - J (unitaryFlow B hB t (x : E)) ≠ 0 :=
    hd.eventually_ne (smul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hne))
  simpa only [hy, sub_ne_zero] using he

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowPostDefect
