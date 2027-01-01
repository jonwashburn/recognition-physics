import RecognitionPhysics.Derivation.ConstantsOfNature.NativePositiveSelfAdjointHeatDomain
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeRetainedHeatDuhamel

open Filter MeasureTheory LinearPMap
open RecognitionPhysics.Derivation.Foundation
open NativePhotonCoupledOperator
open NativeFullSourceEuclideanKernel
open scoped Topology InnerProductSpace BigOperators ComplexConjugate

section WeakInterpolation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

theorem heat_derivative_pos (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (s : ℝ) (hs : 0 < s) (x : A.domain) :
    HasDerivAt (fun u => heat A hA hp u (x : E))
      (-heat A hA hp s (A x)) s := by
  have h := oddHeat_derivative A hA hp s x
  rw [abs_of_pos hs] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
  change 0 < u at hu
  simp only [oddExtension, if_pos (le_of_lt hu)]

def twoArm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (hpA : PositiveOnDomain A)
    (V : E →L[ℂ] E) (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t : ℝ) (x y : A.domain) (s : ℝ) : ℂ :=
  inner ℂ (heat A hA hpA s (x : E))
    (heat (boundedPerturb A V) hB hpB (t-s) (y : E))

def twoArmInsertion (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t : ℝ) (x y : E) (s : ℝ) : ℂ :=
  inner ℂ (heat A hA hpA s x)
    (V (heat (boundedPerturb A V) hB hpB (t-s) y))

theorem twoArm_hasDerivAt (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t s : ℝ) (hs : 0 < s) (hst : s < t) (x y : A.domain) :
    HasDerivAt (twoArm A hA hpA V hB hpB t x y)
      (twoArmInsertion A hA hpA V hB hpB t (x : E) (y : E) s) s := by
  let B := boundedPerturb A V
  let yB : B.domain := ⟨(y : E),y.property⟩
  have hts : 0 < t-s := sub_pos.mpr hst
  have hx := heat_derivative_pos A hA hpA s hs x
  have hy : HasDerivAt (fun u => heat B hB hpB (t-u) (y : E))
      (heat B hB hpB (t-s) (B yB)) s := by
    simpa only [zero_sub, neg_one_smul, neg_neg] using
      (heat_derivative_pos B hB hpB (t-s) hts yB).scomp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
  let xa : A.domain := ⟨heat A hA hpA s (x : E),
    heat_mem_domain A hA hpA s hs.le x⟩
  let yb : B.domain := ⟨heat B hB hpB (t-s) (y : E),
    heat_mem_domain B hB hpB (t-s) hts.le yB⟩
  let ya : A.domain := ⟨(yb : E),yb.property⟩
  have hax : A xa = heat A hA hpA s (A x) :=
    heat_generator_commute A hA hpA s hs.le x
  have hby : B yb = heat B hB hpB (t-s) (B yB) :=
    heat_generator_commute B hB hpB (t-s) hts.le yB
  have hpert : B yb = A ya+V (yb : E) := rfl
  have hformal := selfAdjoint_formal A hA xa ya
  have hc :
      inner ℂ (xa : E) (heat B hB hpB (t-s) (B yB))+
        inner ℂ (-heat A hA hpA s (A x)) (yb : E) =
      inner ℂ (xa : E) (V (yb : E)) := by
    rw [← hby,hpert,inner_add_right,← hax,inner_neg_left,hformal]
    abel
  simpa only [twoArm,twoArmInsertion,xa,yb,B] using
    (hx.inner ℂ hy).congr_deriv hc

theorem twoArm_continuousOn (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t : ℝ) (ht : 0 ≤ t) (x y : A.domain) :
    ContinuousOn (twoArm A hA hpA V hB hpB t x y) (Set.Icc 0 t) := by
  have hy := (heat_continuousOn (boundedPerturb A V) hB hpB t ht (y : E)).comp
    (continuous_const.sub continuous_id).continuousOn
    (fun s (hs : s ∈ Set.Icc 0 t) =>
      show t-s ∈ Set.Icc 0 t from ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩)
  exact (heat_continuousOn A hA hpA t ht (x : E)).inner (𝕜 := ℂ) hy

theorem twoArmInsertion_continuousOn (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t : ℝ) (ht : 0 ≤ t) (x y : E) :
    ContinuousOn (twoArmInsertion A hA hpA V hB hpB t x y) (Set.Icc 0 t) := by
  have hy := (heat_continuousOn (boundedPerturb A V) hB hpB t ht y).comp
    (continuous_const.sub continuous_id).continuousOn
    (fun s (hs : s ∈ Set.Icc 0 t) =>
      show t-s ∈ Set.Icc 0 t from ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩)
  exact (heat_continuousOn A hA hpA t ht x).inner (𝕜 := ℂ)
    (V.continuous.comp_continuousOn hy)

theorem weak_duhamel (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t : ℝ) (ht : 0 ≤ t) (x y : A.domain) :
    inner ℂ (heat A hA hpA t (x : E)) (y : E)-
        inner ℂ (x : E) (heat (boundedPerturb A V) hB hpB t (y : E)) =
      ∫ s in (0:ℝ)..t,
        twoArmInsertion A hA hpA V hB hpB t (x : E) (y : E) s := by
  have hi : IntervalIntegrable
      (twoArmInsertion A hA hpA V hB hpB t (x : E) (y : E)) volume 0 t :=
    (twoArmInsertion_continuousOn A hA hpA V hB hpB t ht
    (x : E) (y : E)).intervalIntegrable_of_Icc ht
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (twoArm_continuousOn A hA hpA V hB hpB t ht x y)
    (fun s hs => twoArm_hasDerivAt A hA hpA V hB hpB t s hs.1 hs.2 x y) hi
  simpa only [twoArm,sub_self,heat_zero,sub_zero] using hf.symm

theorem weak_duhamel_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t : ℝ) (ht : 0 ≤ t) (x y : A.domain) :
    ‖inner ℂ (heat A hA hpA t (x : E)) (y : E)-
        inner ℂ (x : E) (heat (boundedPerturb A V) hB hpB t (y : E))‖ ≤
      t*‖(x : E)‖*‖V‖*‖(y : E)‖ := by
  rw [weak_duhamel A hA hpA V hB hpB t ht x y]
  have hb (s : ℝ) :
      ‖twoArmInsertion A hA hpA V hB hpB t (x : E) (y : E) s‖ ≤
        ‖(x : E)‖*‖V‖*‖(y : E)‖ := by
    apply (norm_inner_le_norm _ _).trans
    have ha := heat_norm_le A hA hpA s (x : E)
    have hv := V.le_opNorm (heat (boundedPerturb A V) hB hpB (t-s) (y : E))
    have hb := heat_norm_le (boundedPerturb A V) hB hpB (t-s) (y : E)
    calc
      _ ≤ ‖(x : E)‖*(‖V‖*‖(y : E)‖) :=
        mul_le_mul ha (hv.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg V)))
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s (_ : s ∈ Set.uIoc 0 t) => hb s)
  calc
    _ ≤ (‖(x : E)‖*‖V‖*‖(y : E)‖)*|t-0| := hh
    _ = t*‖(x : E)‖*‖V‖*‖(y : E)‖ := by
      rw [sub_zero,abs_of_nonneg ht]
      ring

theorem boundedPerturb_zero_eq (A : E →ₗ.[ℂ] E) : boundedPerturb A 0 = A := by
  apply LinearPMap.ext (f := boundedPerturb A 0) (g := A) rfl
  intro v hv hw
  change A ⟨v,hv⟩+(0 : E) = A ⟨v,hw⟩
  exact add_zero _

theorem heat_inner_symmetry_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (x y : A.domain) :
    inner ℂ (heat A hA hpA t (x : E)) (y : E) =
      inner ℂ (x : E) (heat A hA hpA t (y : E)) := by
  have he := boundedPerturb_zero_eq A
  have hB : IsSelfAdjoint (boundedPerturb A 0) := he.symm ▸ hA
  have hpB : PositiveOnDomain (boundedPerturb A 0) := he.symm ▸ hpA
  have h := weak_duhamel A hA hpA 0 hB hpB t ht x y
  simpa only [he,twoArmInsertion,ContinuousLinearMap.zero_apply,inner_zero_right,
    intervalIntegral.integral_zero,sub_eq_zero] using h

theorem weak_duhamel_matrix (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t : ℝ) (ht : 0 ≤ t) (x y : A.domain) :
    inner ℂ (x : E)
        (heat (boundedPerturb A V) hB hpB t (y : E)-heat A hA hpA t (y : E)) =
      -(∫ s in (0:ℝ)..t,twoArmInsertion A hA hpA V hB hpB t (x : E) (y : E) s) := by
  have h := weak_duhamel A hA hpA V hB hpB t ht x y
  rw [heat_inner_symmetry_domain A hA hpA t ht x y] at h
  rw [inner_sub_right]
  exact (neg_sub _ _).symm.trans (congrArg Neg.neg h)

def StrongDuhamelIdentity (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpA : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) : Prop :=
  ∀ (t : ℝ),0 ≤ t → ∀ y : E,
    heat (boundedPerturb A V) hB hpB t y-heat A hA hpA t y =
      -(∫ s in (0:ℝ)..t,heat A hA hpA s (V (heat (boundedPerturb A V) hB hpB (t-s) y)))

def scalarShift (A : E →ₗ.[ℂ] E) (L : ℝ) : E →ₗ.[ℂ] E :=
  boundedPerturb A ((L : ℂ) • ContinuousLinearMap.id ℂ E)

def FormLowerBound (A : E →ₗ.[ℂ] E) (L : ℝ) : Prop :=
  ∀ x : A.domain, -L*‖(x : E)‖^2 ≤ (inner ℂ (x : E) (A x)).re

theorem scalarShift_positive (A : E →ₗ.[ℂ] E) (L : ℝ)
    (hL : FormLowerBound A L) : PositiveOnDomain (scalarShift A L) := by
  intro x
  have hx := hL x
  change 0 ≤ (inner ℂ (x : E) (A x+(L : ℂ) • (x : E))).re
  rw [inner_add_right,inner_smul_right,Complex.add_re]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hi : (inner ℂ (x : E) (x : E)).re = ‖(x : E)‖^2 := by
    simpa only [RCLike.re_eq_complex_re] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) (x : E))
  rw [hi]
  linarith

theorem bounded_form_lower (V : E →L[ℂ] E) (x : E) :
    -‖V‖*‖x‖^2 ≤ (inner ℂ x (V x)).re := by
  have hc := re_inner_le_norm (𝕜 := ℂ) x (-(V x))
  simp only [inner_neg_right,RCLike.re_eq_complex_re,Complex.neg_re,norm_neg] at hc
  have hn := mul_le_mul_of_nonneg_left (V.le_opNorm x) (norm_nonneg x)
  nlinarith

theorem boundedPerturb_form_lower (A : E →ₗ.[ℂ] E) (L : ℝ)
    (hL : FormLowerBound A L) (V : E →L[ℂ] E) :
    FormLowerBound (boundedPerturb A V) (L+‖V‖) := by
  intro x
  have ha := hL x
  have hv := bounded_form_lower V (x : E)
  rw [boundedPerturb_apply,inner_add_right,Complex.add_re]
  nlinarith

def insertionWord4 (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K : Fin 4 → E →L[ℂ] E)
    (sigma : Equiv.Perm (Fin 4)) (t s1 s2 s3 s4 : ℝ) (y : E) : E :=
  heat A hA hp (t-s1) (K (sigma 0)
    (heat A hA hp (s1-s2) (K (sigma 1)
      (heat A hA hp (s2-s3) (K (sigma 2)
        (heat A hA hp (s3-s4) (K (sigma 3) (heat A hA hp s4 y))))))))

def orderedFour (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K : Fin 4 → E →L[ℂ] E)
    (t : ℝ) (x y : E) : ℂ :=
  ∑ sigma : Equiv.Perm (Fin 4),
    ∫ s1 in (0:ℝ)..t, ∫ s2 in (0:ℝ)..s1,
      ∫ s3 in (0:ℝ)..s2, ∫ s4 in (0:ℝ)..s3,
        inner ℂ x (insertionWord4 A hA hp K sigma t s1 s2 s3 s4 y)

def mixedFour (f : (Fin 4 → ℝ) → ℂ) : ℂ :=
  deriv (fun q0 : ℝ => deriv (fun q1 : ℝ =>
    deriv (fun q2 : ℝ => deriv (fun q3 : ℝ => f ![q0,q1,q2,q3]) 0) 0) 0) 0

def FourMixedHeatIdentity (A : (Fin 4 → ℝ) → E →ₗ.[ℂ] E)
    (hA : ∀ q,IsSelfAdjoint (A q)) (hp : ∀ q,PositiveOnDomain (A q))
    (K : Fin 4 → E →L[ℂ] E) (t : ℝ) : Prop :=
  ∀ (_ht : 0 ≤ t) (x y : (A 0).domain),
    mixedFour (fun q => inner ℂ (x : E) (heat (A q) (hA q) (hp q) t (y : E))) =
      orderedFour (A 0) (hA 0) (hp 0) K t (x : E) (y : E)
end WeakInterpolation

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeRetainedHeatDuhamel
