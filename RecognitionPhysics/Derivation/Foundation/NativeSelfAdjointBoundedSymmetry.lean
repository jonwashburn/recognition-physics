import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGroup

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointBoundedSymmetry

open Filter RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open NativeSelfAdjointFlowLimit NativeSelfAdjointFlowGroup
open NativeBoundedHamiltonianFlow NativeBoundedFlowComparison
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (P : E →L[ℂ] E)
  (hdom : ∀ x : A.domain, P (x : E) ∈ A.domain)
  (hcomm : ∀ x : A.domain, A ⟨P (x : E), hdom x⟩ = P (A x))

include hdom hcomm

theorem resolvent_commutes (r : ℝ) (hr : r ≠ 0) (x : E) :
    resolvent A hA r hr (P x) = P (resolvent A hA r hr x) := by
  let y := inverseDomain A hA r hr x
  have he : shift A r ⟨P (y : E), hdom y⟩ = P x := by
    rw [shift_apply, hcomm, ← map_smul, ← map_add]
    exact congrArg P (shift_resolvent A hA r hr x)
  have h := resolvent_shift A hA r hr ⟨P (y : E), hdom y⟩
  change resolvent A hA r hr (shift A r ⟨P (y : E), hdom y⟩) = P (y : E) at h
  rw [he] at h
  simpa only [y, inverseDomain_coe] using h

theorem regularized_commutes (r : ℝ) (hr : r ≠ 0) :
    Commute P (regularized A hA r hr) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.mul_apply, regularized_apply, map_smul, map_add,
    resolvent_commutes A hA P hdom hcomm]

theorem flow_commutes (t : ℝ) (x : E) :
    unitaryFlow A hA t (P x) = P (unitaryFlow A hA t x) := by
  have he (n : ℕ) : approximateFlow A hA n t (P x) =
      P (approximateFlow A hA n t x) := by
    have h := (commute_evolution_right P (approximation A hA n)
      (regularized_commutes A hA P hdom hcomm (scale n)
        (ne_of_gt (scale_pos n))) t).eq
    exact (congrArg (fun T : E →L[ℂ] E => T x) h).symm
  apply tendsto_nhds_unique (unitaryFlow_tendsto A hA t (P x))
  simpa only [he] using P.continuous.continuousAt.tendsto.comp
    (unitaryFlow_tendsto A hA t x)

theorem fixed_event_retained (t : ℝ) (x : E) (hx : P x = x) :
    P (unitaryFlow A hA t x) = unitaryFlow A hA t x := by
  rw [← flow_commutes A hA P hdom hcomm, hx]

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointBoundedSymmetry
