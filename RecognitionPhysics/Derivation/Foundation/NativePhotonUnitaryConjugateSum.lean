import RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryOperator

set_option maxHeartbeats 200000

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryConjugateSum

open NativePhotonUnitaryOperator

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem conjugate_add (e : E ≃ₗᵢ[ℂ] F) (A B : E →ₗ.[ℂ] E) :
    conjugate e (A + B) = conjugate e A + conjugate e B := by
  apply LinearPMap.ext
  · apply Submodule.ext
    intro x
    rfl
  · intro x hx hy
    change e (A ⟨e.symm x, hx.1⟩ + B ⟨e.symm x, hx.2⟩) =
      e (A ⟨e.symm x, hy.1⟩) + e (B ⟨e.symm x, hy.2⟩)
    exact e.map_add _ _

theorem conjugate_symm_conjugate (e : E ≃ₗᵢ[ℂ] F) (A : E →ₗ.[ℂ] E) :
    conjugate e.symm (conjugate e A) = A := by
  apply LinearPMap.ext
  · apply Submodule.ext
    intro x
    change e.symm (e x) ∈ A.domain ↔ x ∈ A.domain
    rw [e.symm_apply_apply]
  · intro x hx hy
    change e.symm (e (A
      (pullDomain e A
        (pullDomain e.symm (conjugate e A) ⟨x, hx⟩)))) = A ⟨x, hy⟩
    rw [e.symm_apply_apply]
    apply congrArg A
    apply Subtype.ext
    change e.symm (e x) = x
    exact e.symm_apply_apply x

end RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryConjugateSum
end
