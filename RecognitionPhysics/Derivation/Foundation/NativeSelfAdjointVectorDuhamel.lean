import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowPerturbation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointVectorDuhamel

open NativeSelfAdjointFlowGroup NativeSelfAdjointFlowContinuity
open NativeSelfAdjointFlowGenerator NativeSelfAdjointFlowDomain
open NativePhotonCoupledOperator
open MeasureTheory Set
set_option maxHeartbeats 2400000
attribute [local irreducible] unitaryFlow
variable {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [CompleteSpace E]

def integrand (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (t : ℝ) (x : E) (s : ℝ) : E :=
  Complex.I • unitaryFlow A hA (t - s)
    (V (unitaryFlow (boundedPerturb A V)
      (boundedPerturb_isSelfAdjoint A hA V hV) s x))

theorem integrand_joint_continuous (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y)) (t : ℝ) :
    Continuous (fun p : E × ℝ => integrand A hA V hV t p.1 p.2) := by
  let C := boundedPerturb A V
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V hV
  have hAj : Continuous (fun p : ℝ × E => unitaryFlow A hA p.1 p.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun s => (unitaryFlow A hA s).isometry.lipschitz)
      (unitaryFlow_continuous A hA)
  have hCj : Continuous (fun p : ℝ × E => unitaryFlow C hC p.1 p.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun s => (unitaryFlow C hC s).isometry.lipschitz)
      (unitaryFlow_continuous C hC)
  have hc : Continuous (fun p : E × ℝ =>
      unitaryFlow A hA (t - p.2) (V (unitaryFlow C hC p.2 p.1))) :=
    hAj.comp ((continuous_const.sub continuous_snd).prodMk
      (V.continuous.comp (hCj.comp (continuous_snd.prodMk continuous_fst))))
  exact hc.const_smul Complex.I

theorem flow_inner_transport (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (y v : E) (t s : ℝ) :
    inner ℂ (unitaryFlow A hA (s - t) y) v =
      inner ℂ y (unitaryFlow A hA (t - s) v) := by
  have hh := (unitaryFlow A hA (t - s)).inner_map_map
    (unitaryFlow A hA (s - t) y) v
  rw [← unitaryFlow_add, show t - s + (s - t) = 0 by ring,
    unitaryFlow_zero] at hh
  exact hh.symm

theorem duhamel_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (x : A.domain) (t : ℝ) :
    unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) t (x : E) -
      unitaryFlow A hA t (x : E) =
        ∫ s in (0 : ℝ)..t, integrand A hA V hV t (x : E) s := by
  let C := boundedPerturb A V
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V hV
  have hc : Continuous (integrand A hA V hV t (x : E)) :=
    (integrand_joint_continuous A hA V hV t).comp
      (continuous_const.prodMk continuous_id)
  have hy (y : A.domain) :
      inner ℂ (y : E) (unitaryFlow C hC t (x : E) - unitaryFlow A hA t (x : E)) =
        inner ℂ (y : E) (∫ s in (0 : ℝ)..t, integrand A hA V hV t (x : E) s) := by
    have hd (s : ℝ) : HasDerivAt
        (fun r => inner ℂ (unitaryFlow A hA (r - t) (y : E))
          (unitaryFlow C hC r (x : E)))
        (inner ℂ (y : E) (integrand A hA V hV t (x : E) s)) s := by
      have hd := NativeSelfAdjointFlowPerturbation.paired_derivative A hA V hV x y t s
      rw [flow_inner_transport A hA (y : E)
        (V (unitaryFlow C hC s (x : E))) t s] at hd
      simpa only [integrand, inner_smul_right] using hd
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s (_ : s ∈ uIcc (0 : ℝ) t) => hd s)
      (((innerSL ℂ (y : E)).continuous.comp hc).intervalIntegrable (μ := volume) 0 t)
    have hm := (innerSL ℂ (y : E)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
    change (∫ s in (0 : ℝ)..t, inner ℂ (y : E) (integrand A hA V hV t (x : E) s)) =
      inner ℂ (y : E) (∫ s in (0 : ℝ)..t, integrand A hA V hV t (x : E) s) at hm
    rw [hm] at hi
    have hz := flow_inner_transport A hA (y : E) (x : E) t 0
    simp only [zero_sub, sub_zero] at hz
    simpa only [sub_self, zero_sub, unitaryFlow_zero, hz, ← inner_sub_right] using hi.symm
  have hall (y : E) :
      inner ℂ y (unitaryFlow C hC t (x : E) - unitaryFlow A hA t (x : E)) =
        inner ℂ y (∫ s in (0 : ℝ)..t, integrand A hA V hV t (x : E) s) := by
    have hs : IsClosed {y : E |
        inner ℂ y (unitaryFlow C hC t (x : E) - unitaryFlow A hA t (x : E)) =
          inner ℂ y (∫ s in (0 : ℝ)..t, integrand A hA V hV t (x : E) s)} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    exact hs.closure_subset_iff.mpr (fun y hy' => hy ⟨y,hy'⟩) (hA.dense_domain y)
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [inner_sub_right, hall, sub_self]

theorem duhamel_all_inputs (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y)) (x : E) (t : ℝ) :
    unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) t x -
      unitaryFlow A hA t x = ∫ s in (0 : ℝ)..t, integrand A hA V hV t x s := by
  have hi : Continuous (fun y : E => ∫ s in (0 : ℝ)..t, integrand A hA V hV t y s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (integrand_joint_continuous A hA V hV t) 0 t
  have hc : IsClosed {y : E |
      unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) t y -
        unitaryFlow A hA t y = ∫ s in (0 : ℝ)..t, integrand A hA V hV t y s} :=
    isClosed_eq ((unitaryFlow _ _ t).continuous.sub (unitaryFlow A hA t).continuous) hi
  exact hc.closure_subset_iff.mpr
    (fun y hy => duhamel_domain A hA V hV ⟨y, hy⟩ t) (hA.dense_domain x)

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointVectorDuhamel
