import RecognitionPhysics.Derivation.Foundation.NativePhotonSelfAdjointCriterion
import Mathlib.Analysis.SpecificLimits.Normed

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonNeumannPerturbation

open LinearPMap
open scoped InnerProductSpace
noncomputable section

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def perturbed (A : E →ₗ.[ℂ] E) (V : A.domain →ₗ[ℂ] E) :
    E →ₗ.[ℂ] E :=
  ⟨A.domain, A.toFun + V⟩

theorem perturbed_domain (A : E →ₗ.[ℂ] E) (V : A.domain →ₗ[ℂ] E) :
    (perturbed A V).domain = A.domain := rfl

theorem perturbed_apply (A : E →ₗ.[ℂ] E)
    (V : A.domain →ₗ[ℂ] E) (u : A.domain) :
    perturbed A V u = A u + V u := rfl

theorem perturbed_denseDomain (A : E →ₗ.[ℂ] E)
    (V : A.domain →ₗ[ℂ] E) (hDense : Dense (A.domain : Set E)) :
    Dense ((perturbed A V).domain : Set E) := hDense

theorem perturbed_isFormalAdjoint (A : E →ₗ.[ℂ] E)
    (V : A.domain →ₗ[ℂ] E) (hA : A.IsFormalAdjoint A)
    (hV : ∀ u v : A.domain,
      inner ℂ (V u) (v : E) = inner ℂ (u : E) (V v)) :
    (perturbed A V).IsFormalAdjoint (perturbed A V) := by
  intro u v
  change inner ℂ (A u + V u) (v : E) = inner ℂ (u : E) (A v + V v)
  rw [inner_add_left, inner_add_right, hA u v, hV u v]

def oneAddUnit (T : E →L[ℂ] E) (hT : ‖T‖ < 1) : (E →L[ℂ] E)ˣ :=
  Units.oneSub (-T) (by simpa only [norm_neg] using hT)

theorem oneAddUnit_val (T : E →L[ℂ] E) (hT : ‖T‖ < 1) :
    (oneAddUnit T hT : E →L[ℂ] E) = 1 + T := by
  change 1 - -T = 1 + T
  exact sub_neg_eq_add _ _

def neumannInverse (T : E →L[ℂ] E) (hT : ‖T‖ < 1) : E →L[ℂ] E :=
  ↑((oneAddUnit T hT)⁻¹)

theorem one_add_mul_neumannInverse (T : E →L[ℂ] E) (hT : ‖T‖ < 1) :
    (1 + T) * neumannInverse T hT = 1 := by
  rw [← oneAddUnit_val T hT]
  exact (oneAddUnit T hT).mul_inv

theorem neumannInverse_mul_one_add (T : E →L[ℂ] E) (hT : ‖T‖ < 1) :
    neumannInverse T hT * (1 + T) = 1 := by
  rw [← oneAddUnit_val T hT]
  exact (oneAddUnit T hT).inv_mul

theorem one_add_neumannInverse_apply (T : E →L[ℂ] E)
    (hT : ‖T‖ < 1) (f : E) :
    neumannInverse T hT f + T (neumannInverse T hT f) = f := by
  have h := congrArg (fun L : E →L[ℂ] E => L f)
    (one_add_mul_neumannInverse T hT)
  simpa only [ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply] using h

theorem perturbed_real_shift_surjective
    (A : E →ₗ.[ℂ] E) (V : A.domain →ₗ[ℂ] E)
    (R : E →L[ℂ] E) (hR : ∀ x, R x ∈ A.domain) (r : ℝ)
    (hRight : ∀ x, A ⟨R x, hR x⟩ + (r : ℂ) • R x = x)
    (T : E →L[ℂ] E) (hTapply : ∀ x, T x = V ⟨R x, hR x⟩)
    (hT : ‖T‖ < 1) :
    Function.Surjective (fun u : (perturbed A V).domain =>
      perturbed A V u + (r : ℂ) • (u : E)) := by
  intro f
  let w : E := neumannInverse T hT f
  refine ⟨⟨R w, hR w⟩, ?_⟩
  change A ⟨R w, hR w⟩ + V ⟨R w, hR w⟩ + (r : ℂ) • R w = f
  calc
    A ⟨R w, hR w⟩ + V ⟨R w, hR w⟩ + (r : ℂ) • R w =
        (A ⟨R w, hR w⟩ + (r : ℂ) • R w) + V ⟨R w, hR w⟩ :=
      add_right_comm _ _ _
    _ = w + T w := by rw [hRight w, ← hTapply w]
    _ = f := one_add_neumannInverse_apply T hT f

theorem perturbed_isSelfAdjoint
    (A : E →ₗ.[ℂ] E) (V : A.domain →ₗ[ℂ] E)
    (hDense : Dense (A.domain : Set E)) (hA : A.IsFormalAdjoint A)
    (hV : ∀ u v : A.domain,
      inner ℂ (V u) (v : E) = inner ℂ (u : E) (V v))
    (R : E →L[ℂ] E) (hR : ∀ x, R x ∈ A.domain) (r : ℝ)
    (hRight : ∀ x, A ⟨R x, hR x⟩ + (r : ℂ) • R x = x)
    (T : E →L[ℂ] E) (hTapply : ∀ x, T x = V ⟨R x, hR x⟩)
    (hT : ‖T‖ < 1) : IsSelfAdjoint (perturbed A V) := by
  exact NativePhotonSelfAdjointCriterion.isSelfAdjoint_of_surjective_real_shift
    (perturbed A V) (perturbed_denseDomain A V hDense)
    (perturbed_isFormalAdjoint A V hA hV) r
    (perturbed_real_shift_surjective A V R hR r hRight T hTapply hT)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonNeumannPerturbation
