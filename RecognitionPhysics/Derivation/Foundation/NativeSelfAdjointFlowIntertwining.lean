import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGroup

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowIntertwining
open RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open NativeSelfAdjointFlowLimit NativeSelfAdjointFlowGroup
open NativeBoundedHamiltonianFlow NativeBoundedFlowComparison
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (T : E →L[ℂ] E)
  (hdom : ∀ x : A.domain, T (x : E) ∈ A.domain)
  (hcomm : ∀ x : A.domain, A ⟨T (x : E), hdom x⟩ = T (A x))

include hdom hcomm

theorem resolvent_commute (r : ℝ) (hr : r ≠ 0) :
    Commute T (resolvent A hA r hr) := by
  show T * resolvent A hA r hr = resolvent A hA r hr * T
  apply ContinuousLinearMap.ext
  intro x
  let y := inverseDomain A hA r hr x
  let Ty : A.domain := ⟨T (y : E), hdom y⟩
  have he : shift A r Ty = T x := by
    change A Ty + (Complex.I * (r : ℂ)) • T (y : E) = T x
    rw [hcomm y, ← T.map_smul, ← T.map_add]
    exact congrArg T (shift_inverseDomain A hA r hr x)
  have hy : Ty = inverseDomain A hA r hr (T x) := by
    apply shift_injective A hA r hr
    rw [he, shift_inverseDomain]
  exact congrArg (fun z : A.domain => (z : E)) hy

theorem regularized_commute (r : ℝ) (hr : r ≠ 0) :
    Commute T (regularized A hA r hr) := by
  unfold regularized
  exact ((resolvent_commute A hA T hdom hcomm r hr).add_right
    (resolvent_commute A hA T hdom hcomm (-r) (neg_ne_zero.mpr hr))).smul_right _

theorem approximateFlow_commute (n : ℕ) (t : ℝ) (x : E) :
    T (approximateFlow A hA n t x) = approximateFlow A hA n t (T x) := by
  have hc := commute_evolution_right T (approximation A hA n)
    (regularized_commute A hA T hdom hcomm (scale n) (ne_of_gt (scale_pos n))) t
  exact congrArg (fun S : E →L[ℂ] E => S x) hc.eq

theorem unitaryFlow_commute (t : ℝ) (x : E) :
    T (unitaryFlow A hA t x) = unitaryFlow A hA t (T x) := by
  have hl := T.continuous.continuousAt.tendsto.comp (unitaryFlow_tendsto A hA t x)
  have hr := unitaryFlow_tendsto A hA t (T x)
  apply tendsto_nhds_unique hl
  simpa only [Function.comp_def, approximateFlow_commute A hA T hdom hcomm] using hr

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowIntertwining
