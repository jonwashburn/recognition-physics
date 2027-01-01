import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowPerturbation

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointConjugationPerturbation

open NativePhotonCoupledOperator NativeSelfAdjointFlowGroup
open NativeSelfAdjointFlowPerturbation

set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem conjugation_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E)
    (hV : ∀ x y : E, inner ℂ (V x) y = inner ℂ x (V y))
    (B : E →L[ℂ] E) (x : E) (t : ℝ) :
    ‖unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) t
        (B (unitaryFlow (boundedPerturb A V)
          (boundedPerturb_isSelfAdjoint A hA V hV) (-t) x)) -
      unitaryFlow A hA t (B (unitaryFlow A hA (-t) x))‖ ≤
        2 * |t| * ‖V‖ * ‖B‖ * ‖x‖ := by
  let U := fun s => unitaryFlow (boundedPerturb A V)
    (boundedPerturb_isSelfAdjoint A hA V hV) s
  let D := fun s => unitaryFlow A hA s
  have hi : ‖U (-t) x - D (-t) x‖ ≤ |t| * ‖V‖ * ‖x‖ := by
    simpa only [abs_neg] using boundedPerturb_flow_bound A hA V hV x (-t)
  have ho : ‖U t (B (D (-t) x)) - D t (B (D (-t) x))‖ ≤
      |t| * ‖V‖ * (‖B‖ * ‖x‖) := by
    apply (boundedPerturb_flow_bound A hA V hV (B (D (-t) x)) t).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg t) (norm_nonneg V))
    simpa only [D, LinearIsometryEquiv.norm_map] using B.le_opNorm (D (-t) x)
  have he : U t (B (U (-t) x)) - D t (B (D (-t) x)) =
      U t (B (U (-t) x - D (-t) x)) +
        (U t (B (D (-t) x)) - D t (B (D (-t) x))) := by
    rw [map_sub, map_sub]
    abel
  change ‖U t (B (U (-t) x)) - D t (B (D (-t) x))‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖U t (B (U (-t) x - D (-t) x))‖ +
        ‖U t (B (D (-t) x)) - D t (B (D (-t) x))‖ := norm_add_le _ _
    _ ≤ ‖B‖ * (|t| * ‖V‖ * ‖x‖) + |t| * ‖V‖ * (‖B‖ * ‖x‖) := by
      apply add_le_add _ ho
      rw [(U t).norm_map]
      exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg B))
    _ = _ := by ring

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointConjugationPerturbation
