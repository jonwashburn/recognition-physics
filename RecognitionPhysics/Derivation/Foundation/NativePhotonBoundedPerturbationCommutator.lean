import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonBoundedPerturbationCommutator

open NativePhotonCoupledOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem boundedPerturb_commutator_action
    (A : E →ₗ.[ℂ] E) (V C : E →L[ℂ] E) (e : E ≃ₗᵢ[ℂ] E)
    (hA : ∀ (x : A.domain) (hp : e (x : E) ∈ A.domain),
      A ⟨e (x : E), hp⟩ = e (A x))
    (hV : ∀ x : E, V (e x) = e (V x) + C x)
    (x : A.domain) (hp : e (x : E) ∈ A.domain) :
    boundedPerturb A V ⟨e (x : E), hp⟩ =
      e (boundedPerturb A V x) + C (x : E) := by
  calc
    boundedPerturb A V ⟨e (x : E), hp⟩ =
        A ⟨e (x : E), hp⟩ + V (e (x : E)) := rfl
    _ = e (A x) + (e (V (x : E)) + C (x : E)) :=
      congrArg₂ (fun u v : E => u + v) (hA x hp) (hV (x : E))
    _ = e (A x + V (x : E)) + C (x : E) := by
      rw [map_add, add_assoc]
    _ = e (boundedPerturb A V x) + C (x : E) := rfl

end RecognitionPhysics.Derivation.Foundation.NativePhotonBoundedPerturbationCommutator
