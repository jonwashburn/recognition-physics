import RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveFormGround
import RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveRealResolvent

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGroundResolventKernel
open NativePhotonPositiveFormGround
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

@[simp] theorem energyShift_domain (A : E →ₗ.[ℂ] E) (e : ℝ) :
    (energyShift A e).domain = A.domain := rfl

theorem energyShift_isSelfAdjoint (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (e : ℝ) :
    IsSelfAdjoint (energyShift A e) := by
  let B := energyShift A e
  have ha : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hDense : Dense (B.domain : Set E) := hA.dense_domain
  have hSymA : A.IsFormalAdjoint A := by
    simpa only [ha] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  have hSymB : B.IsFormalAdjoint B := energyShift_formal A hSymA e
  have hAdj : B.adjoint.IsFormalAdjoint B := LinearPMap.adjoint_isFormalAdjoint hDense
  have hBack : (energyShift B.adjoint (-e)).IsFormalAdjoint A := by
    intro y x
    have hp := hAdj y x
    change inner ℂ (B.adjoint y) (x : E) =
      inner ℂ (y : E) (A x - (e : ℂ) • (x : E)) at hp
    rw [inner_sub_right, inner_smul_right] at hp
    change inner ℂ (B.adjoint y - ((-e : ℝ) : ℂ) • (y : E)) (x : E) =
      inner ℂ (y : E) (A x)
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, hp]
    simp only [Complex.ofReal_neg]
    ring
  have hBackLe : energyShift B.adjoint (-e) ≤ A := by
    have h := hBack.symm.le_adjoint hA.dense_domain
    simpa only [ha] using h
  apply LinearPMap.isSelfAdjoint_def.mpr
  change B.adjoint = B
  apply le_antisymm
  · refine ⟨hBackLe.1, ?_⟩
    intro y x hyx
    have hval := hBackLe.2 hyx
    change B.adjoint y - ((-e : ℝ) : ℂ) • (y : E) = A x at hval
    change B.adjoint y = A x - (e : ℂ) • (x : E)
    rw [Complex.ofReal_neg, neg_smul, sub_neg_eq_add, hyx] at hval
    exact eq_sub_iff_add_eq.mpr hval
  · exact hSymB.le_adjoint hDense

end RecognitionPhysics.Derivation.Foundation.NativePhotonGroundResolventKernel
end
