import RecognitionPhysics.Derivation.ConstantsOfNature.NativeRetainedHeatDuhamelCore
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeRetainedStrongDuhamel

open Filter MeasureTheory LinearPMap
open RecognitionPhysics.Derivation.Foundation NativePhotonCoupledOperator
open NativeFullSourceEuclideanKernel NativeRetainedHeatDuhamel
open scoped Topology InnerProductSpace BigOperators

section FullHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

theorem heat_curve_continuousOn (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (f : ℝ → E)
    (hf : ContinuousOn f (Set.Icc 0 t)) :
    ContinuousOn (fun s => heat A hA hpA s (f s)) (Set.Icc 0 t) := by
  intro s0 hs0
  have hsmall : Tendsto (fun s => ‖f s-f s0‖)
      (𝓝[Set.Icc 0 t] s0) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      ((hf s0 hs0).sub (continuousWithinAt_const (b := f s0))).norm.tendsto
  have hnoise : Tendsto (fun s => heat A hA hpA s (f s-f s0))
      (𝓝[Set.Icc 0 t] s0) (𝓝 0) :=
    squeeze_zero_norm (fun s => heat_norm_le A hA hpA s (f s-f s0)) hsmall
  have hfixed := heat_continuousOn A hA hpA t ht (f s0) s0 hs0
  simpa only [_root_.map_sub,sub_add_cancel,zero_add] using hnoise.add hfixed

def insertionVector (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (y : E) (s : ℝ) : E :=
  heat A hA hpA s (V (heat (boundedPerturb A V) hB hpB (t-s) y))

theorem insertionVector_continuousOn (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (ht : 0 ≤ t) (y : E) :
    ContinuousOn (insertionVector A hA hpA V hB hpB t y) (Set.Icc 0 t) := by
  have hy := (heat_continuousOn (boundedPerturb A V) hB hpB t ht y).comp
    (continuous_const.sub continuous_id).continuousOn
    (fun s (hs : s ∈ Set.Icc 0 t) =>
      show t-s ∈ Set.Icc 0 t from ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩)
  exact heat_curve_continuousOn A hA hpA t ht _
    (V.continuous.comp_continuousOn hy)

theorem insertionVector_integrable (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (ht : 0 ≤ t) (y : E) :
    IntervalIntegrable (insertionVector A hA hpA V hB hpB t y) volume 0 t :=
  (insertionVector_continuousOn A hA hpA V hB hpB t ht y).intervalIntegrable_of_Icc ht

theorem insertionVector_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t s : ℝ) (y : E) :
    ‖insertionVector A hA hpA V hB hpB t y s‖ ≤ ‖V‖*‖y‖ := by
  exact (heat_norm_le A hA hpA s _).trans
    ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (heat_norm_le (boundedPerturb A V) hB hpB (t-s) y) (norm_nonneg V)))

def duhamelVector (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (y : E) : E :=
  ∫ s in (0:ℝ)..t,insertionVector A hA hpA V hB hpB t y s

theorem duhamelVector_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (ht : 0 ≤ t) (y : E) :
    ‖duhamelVector A hA hpA V hB hpB t y‖ ≤ t*‖V‖*‖y‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s (_ : s ∈ Set.uIoc 0 t) => insertionVector_norm A hA hpA V hB hpB t s y)
  simpa only [duhamelVector,sub_zero,abs_of_nonneg ht,mul_assoc,mul_comm,mul_left_comm]
    using h

theorem duhamelVector_sub (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (ht : 0 ≤ t) (x y : E) :
    duhamelVector A hA hpA V hB hpB t (x-y) =
      duhamelVector A hA hpA V hB hpB t x-duhamelVector A hA hpA V hB hpB t y := by
  simpa only [duhamelVector,insertionVector,_root_.map_sub] using
    intervalIntegral.integral_sub
      (insertionVector_integrable A hA hpA V hB hpB t ht x)
      (insertionVector_integrable A hA hpA V hB hpB t ht y)

theorem duhamelVector_continuous (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (ht : 0 ≤ t) :
    Continuous (duhamelVector A hA hpA V hB hpB t) := by
  apply (LipschitzWith.of_dist_le' (K := t*‖V‖) _).continuous
  intro x y
  rw [dist_eq_norm,← duhamelVector_sub A hA hpA V hB hpB t ht,dist_eq_norm]
  exact duhamelVector_norm A hA hpA V hB hpB t ht (x-y)

theorem heat_inner_symmetry (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (x y : E) :
    inner ℂ (heat A hA hpA t x) y = inner ℂ x (heat A hA hpA t y) := by
  exact eqOn_closure₂'
    (s := (A.domain : Set E)) (t := (A.domain : Set E))
    (fun x hx y hy => heat_inner_symmetry_domain A hA hpA t ht ⟨x,hx⟩ ⟨y,hy⟩)
    (fun _ => continuous_const.inner (𝕜 := ℂ) continuous_id)
    (fun _ => (heat A hA hpA t).continuous.inner (𝕜 := ℂ) continuous_const)
    (fun _ => continuous_const.inner (𝕜 := ℂ) (heat A hA hpA t).continuous)
    (fun _ => continuous_id.inner (𝕜 := ℂ) continuous_const)
    x (hA.dense_domain x) y (hA.dense_domain y)

theorem strong_duhamel_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (ht : 0 ≤ t) (y : A.domain) :
    heat (boundedPerturb A V) hB hpB t (y : E)-heat A hA hpA t (y : E) =
      -duhamelVector A hA hpA V hB hpB t (y : E) := by
  apply ext_inner_left ℂ
  intro x
  have he := Continuous.ext_on hA.dense_domain
    (continuous_id.inner (𝕜 := ℂ) continuous_const)
    (continuous_id.inner (𝕜 := ℂ) continuous_const)
    (f := fun u : E => inner ℂ u
      (heat (boundedPerturb A V) hB hpB t (y : E)-heat A hA hpA t (y : E)))
    (g := fun u : E => inner ℂ u (-duhamelVector A hA hpA V hB hpB t (y : E)))
    (by
      intro u hu
      have hw := weak_duhamel_matrix A hA hpA V hB hpB t ht ⟨u,hu⟩ y
      have hi := (innerSL ℂ u).intervalIntegral_comp_comm
        (insertionVector_integrable A hA hpA V hB hpB t ht (y : E))
      change (∫ s in (0:ℝ)..t,inner ℂ u
        (insertionVector A hA hpA V hB hpB t (y : E) s)) =
          inner ℂ u (duhamelVector A hA hpA V hB hpB t (y : E)) at hi
      change inner ℂ u
        (heat (boundedPerturb A V) hB hpB t (y : E)-heat A hA hpA t (y : E)) =
          inner ℂ u (-duhamelVector A hA hpA V hB hpB t (y : E))
      rw [inner_neg_right,← hi]
      apply hw.trans
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      have hs0 : 0 ≤ s := (Set.uIcc_of_le ht ▸ hs).1
      exact heat_inner_symmetry A hA hpA s hs0 u
        (V (heat (boundedPerturb A V) hB hpB (t-s) (y : E))))
  exact congrFun he x

theorem strong_duhamel (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) :
    StrongDuhamelIdentity A hA hpA V hB hpB := by
  intro t ht y
  have he := Continuous.ext_on hA.dense_domain
    ((heat (boundedPerturb A V) hB hpB t).continuous.sub (heat A hA hpA t).continuous)
    (duhamelVector_continuous A hA hpA V hB hpB t ht).neg
    (fun z hz => strong_duhamel_domain A hA hpA V hB hpB t ht ⟨z,hz⟩)
  exact congrFun he y

theorem strong_duhamel_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (ht : 0 ≤ t) (y : E) :
    ‖heat (boundedPerturb A V) hB hpB t y-heat A hA hpA t y‖ ≤ t*‖V‖*‖y‖ := by
  rw [strong_duhamel A hA hpA V hB hpB t ht y,norm_neg]
  exact duhamelVector_norm A hA hpA V hB hpB t ht y

end FullHilbert

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeRetainedStrongDuhamel
