import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl

open RecognitionPhysics.Derivation.Foundation
open NativePhotonPhysicalField NativePhotonExponentialVector
open scoped InnerProductSpace

local instance (i : ℕ) : NormedSpace ℂ (Sector i) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def cocycle (z w : Sector 1) : ℂ :=
  Complex.exp (-Complex.I * ((inner ℂ z w).im : ℂ))

theorem amplitude_comp (z w g : Sector 1) :
    amplitude w g * amplitude z (g + w) =
      cocycle z w * amplitude (z + w) g := by
  have hc := Complex.sub_conj (inner ℂ z w)
  rw [inner_conj_symm] at hc
  push_cast at hc
  unfold amplitude cocycle
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [inner_add_left, inner_add_right]
  linear_combination (-1 / 2 : ℂ) * hc

theorem spanVector_span :
    Submodule.span ℂ (Set.range spanVector) = ⊤ := by
  exact (Submodule.span_range_subtype_eq_top_iff exponentialSpan
    (fun g => (spanVector g).property)).2 exponentialSpan_eq.symm

theorem spanLinear_ext {f g : exponentialSpan →ₗ[ℂ] exponentialSpan}
    (h : ∀ z, f (spanVector z) = g (spanVector z)) : f = g :=
  LinearMap.ext_on_range spanVector_span h

theorem spanWeyl_spanVector (z g : Sector 1) :
    spanWeyl z (spanVector g) = amplitude z g • spanVector (g + z) := by
  apply Subtype.ext
  exact spanWeyl_generator z g

theorem spanWeyl_comp (z w : Sector 1) (x : exponentialSpan) :
    spanWeyl z (spanWeyl w x) = cocycle z w • spanWeyl (z + w) x := by
  have h : (spanWeyl z).toLinearMap.comp (spanWeyl w).toLinearMap =
      cocycle z w • (spanWeyl (z + w)).toLinearMap := by
    apply spanLinear_ext
    intro g
    simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      spanWeyl_spanVector, map_smul, smul_smul, LinearMap.smul_apply]
    rw [amplitude_comp]
    congr 2
    abel
  exact LinearMap.congr_fun h x

theorem spanWeyl_zero (x : exponentialSpan) : spanWeyl 0 x = x := by
  have h : (spanWeyl 0).toLinearMap = LinearMap.id := by
    apply spanLinear_ext
    intro g
    simp [spanWeyl_spanVector, amplitude]
  exact LinearMap.congr_fun h x

theorem cocycle_neg_left (z : Sector 1) : cocycle (-z) z = 1 := by
  have hi : (inner ℂ z z).im = 0 := Complex.conj_eq_iff_im.mp (inner_conj_symm z z)
  simp only [cocycle, inner_neg_left, Complex.neg_im, hi,
    neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem cocycle_neg_right (z : Sector 1) : cocycle z (-z) = 1 := by
  have hi : (inner ℂ z z).im = 0 := Complex.conj_eq_iff_im.mp (inner_conj_symm z z)
  simp only [cocycle, inner_neg_right, Complex.neg_im, hi,
    neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

theorem spanWeyl_left_inverse (z : Sector 1) (x : exponentialSpan) :
    spanWeyl (-z) (spanWeyl z x) = x := by
  rw [spanWeyl_comp, cocycle_neg_left, neg_add_cancel, spanWeyl_zero, one_smul]

theorem spanWeyl_right_inverse (z : Sector 1) (x : exponentialSpan) :
    spanWeyl z (spanWeyl (-z) x) = x := by
  rw [spanWeyl_comp, cocycle_neg_right, add_neg_cancel, spanWeyl_zero, one_smul]

def spanWeylEquiv (z : Sector 1) : exponentialSpan ≃ₗᵢ[ℂ] exponentialSpan :=
  LinearIsometryEquiv.ofLinearIsometry (spanWeyl z) (spanWeyl (-z)).toLinearMap
    (LinearMap.ext (fun x => spanWeyl_right_inverse z x))
    (LinearMap.ext (fun x => spanWeyl_left_inverse z x))

abbrev closedExponentialSpan := exponentialSpan.topologicalClosure

local instance : NormedSpace ℂ closedExponentialSpan := inferInstance
local instance : ContinuousConstSMul ℂ closedExponentialSpan := inferInstance

def intoClosed : exponentialSpan →ₗ[ℂ] closedExponentialSpan :=
  Submodule.inclusion exponentialSpan.le_topologicalClosure

theorem intoClosed_dense : DenseRange intoClosed := by
  change DenseRange (Set.inclusion
    (show (exponentialSpan : Set Carrier) ⊆ closedExponentialSpan from
      exponentialSpan.le_topologicalClosure))
  apply (denseRange_inclusion_iff _).2
  exact subset_rfl

def closedWeyl (z : Sector 1) :
    closedExponentialSpan ≃ₗᵢ[ℂ] closedExponentialSpan :=
  (spanWeylEquiv z).toLinearEquiv.extendOfIsometry intoClosed intoClosed
    intoClosed_dense intoClosed_dense (by
      intro x
      change ‖spanWeyl z x‖ = ‖x‖
      exact (spanWeyl z).norm_map x)

theorem closedWeyl_intoClosed (z : Sector 1) (x : exponentialSpan) :
    closedWeyl z (intoClosed x) = intoClosed (spanWeyl z x) := by
  rw [closedWeyl, LinearEquiv.extendOfIsometry_eq]
  rfl

theorem closedWeyl_symm_intoClosed (z : Sector 1) (x : exponentialSpan) :
    (closedWeyl z).symm (intoClosed x) = intoClosed (spanWeyl (-z) x) := by
  rw [closedWeyl, LinearEquiv.extendOfIsometry_symm_eq]
  rfl

theorem closedWeyl_generator (z g : Sector 1) :
    closedWeyl z (intoClosed (spanVector g)) =
      amplitude z g • intoClosed (spanVector (g + z)) := by
  rw [closedWeyl_intoClosed, spanWeyl_spanVector, map_smul]

theorem closedWeyl_zero (x : closedExponentialSpan) : closedWeyl 0 x = x := by
  have h : (fun x => closedWeyl 0 x) = (fun x => x) := by
    apply intoClosed_dense.equalizer (closedWeyl 0).continuous continuous_id
    funext y
    change closedWeyl 0 (intoClosed y) = intoClosed y
    rw [closedWeyl_intoClosed, spanWeyl_zero]
  exact congrFun h x

theorem closedWeyl_comp (z w : Sector 1) (x : closedExponentialSpan) :
    closedWeyl z (closedWeyl w x) = cocycle z w • closedWeyl (z + w) x := by
  have h : (fun x => closedWeyl z (closedWeyl w x)) =
      (fun x => cocycle z w • closedWeyl (z + w) x) := by
    apply intoClosed_dense.equalizer
      ((closedWeyl z).continuous.comp (closedWeyl w).continuous)
      ((closedWeyl (z + w)).continuous.const_smul _)
    funext y
    change closedWeyl z (closedWeyl w (intoClosed y)) =
      cocycle z w • closedWeyl (z + w) (intoClosed y)
    rw [closedWeyl_intoClosed, closedWeyl_intoClosed, spanWeyl_comp,
      map_smul, closedWeyl_intoClosed]
  exact congrFun h x

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
