import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGroup

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain

open Filter RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open NativeSelfAdjointCommutation NativeSelfAdjointFlowLimit NativeSelfAdjointFlowGroup
open NativeBoundedHamiltonianFlow NativeBoundedFlowComparison
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem approximateFlow_resolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t r : ℝ) (hr : r ≠ 0) (x : E) :
    approximateFlow A hA n t (resolvent A hA r hr x) =
      resolvent A hA r hr (approximateFlow A hA n t x) := by
  have h := (commute_evolution_right (resolvent A hA r hr) (approximation A hA n)
    (regularized_commute_resolvent A hA (scale n) r (ne_of_gt (scale_pos n)) hr).symm t).eq
  exact (congrArg (fun T : E →L[ℂ] E => T x) h).symm

theorem unitaryFlow_resolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t r : ℝ) (hr : r ≠ 0) (x : E) :
    unitaryFlow A hA t (resolvent A hA r hr x) =
      resolvent A hA r hr (unitaryFlow A hA t x) := by
  apply tendsto_nhds_unique (unitaryFlow_tendsto A hA t (resolvent A hA r hr x))
  simpa only [approximateFlow_resolvent] using
    (resolvent A hA r hr).continuous.continuousAt.tendsto.comp
      (unitaryFlow_tendsto A hA t x)

theorem unitaryFlow_mem_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) : unitaryFlow A hA t (x : E) ∈ A.domain := by
  have hx := resolvent_shift A hA 1 one_ne_zero x
  have he : unitaryFlow A hA t (x : E) = resolvent A hA 1 one_ne_zero
      (unitaryFlow A hA t (A x + (Complex.I * (1 : ℂ)) • (x : E))) := by
    calc
      _ = unitaryFlow A hA t (resolvent A hA 1 one_ne_zero
          (A x + (Complex.I * (1 : ℂ)) • (x : E))) := congrArg _ hx.symm
      _ = _ := unitaryFlow_resolvent A hA t 1 one_ne_zero _
  rw [he]
  exact resolvent_mem_domain A hA 1 one_ne_zero _

theorem unitaryFlow_generator_commute (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) :
    A ⟨unitaryFlow A hA t (x : E), unitaryFlow_mem_domain A hA t x⟩ =
      unitaryFlow A hA t (A x) := by
  let y := A x + (Complex.I * (1 : ℂ)) • (x : E)
  have hres : resolvent A hA 1 one_ne_zero (unitaryFlow A hA t y) =
      unitaryFlow A hA t (x : E) := by
    rw [← unitaryFlow_resolvent]
    exact congrArg (unitaryFlow A hA t) (resolvent_shift A hA 1 one_ne_zero x)
  have he : inverseDomain A hA 1 one_ne_zero (unitaryFlow A hA t y) =
      ⟨unitaryFlow A hA t (x : E), unitaryFlow_mem_domain A hA t x⟩ :=
    Subtype.ext hres
  have hi := shift_resolvent A hA 1 one_ne_zero (unitaryFlow A hA t y)
  rw [he, hres] at hi
  change A ⟨unitaryFlow A hA t (x : E), unitaryFlow_mem_domain A hA t x⟩ +
    (Complex.I * (1 : ℂ)) • unitaryFlow A hA t (x : E) = unitaryFlow A hA t y at hi
  dsimp [y] at hi
  rw [map_add, map_smul] at hi
  exact add_right_cancel hi

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain
