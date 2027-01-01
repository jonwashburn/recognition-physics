import RecognitionPhysics.Derivation.ConstantsOfNature.NativeRetainedHeatPhaseVariationCore
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeRetainedSecondOrderedRecovery

open Filter MeasureTheory LinearPMap
open RecognitionPhysics.Derivation.Foundation NativePhotonCoupledOperator
open NativeFullSourceEuclideanKernel NativeRetainedHeatDuhamel
open NativeRetainedStrongDuhamel NativeRetainedHeatPhaseVariation
open scoped Topology InnerProductSpace BigOperators

section FullHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

theorem heat_parameter_continuousOn {X : Type*} [TopologicalSpace X]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (hp : PositiveOnDomain A)
    (t : ℝ) (ht : 0 ≤ t) (S : Set X) (tau : X → ℝ)
    (htau : ContinuousOn tau S) (hrange : Set.MapsTo tau S (Set.Icc 0 t))
    (f : X → E) (hf : ContinuousOn f S) :
    ContinuousOn (fun x => heat A hA hp (tau x) (f x)) S := by
  intro x0 hx0
  have hsmall : Tendsto (fun x => ‖f x-f x0‖) (𝓝[S] x0) (𝓝 0) := by
    simpa only [sub_self,norm_zero] using
      ((hf x0 hx0).sub (continuousWithinAt_const (b := f x0))).norm.tendsto
  have hnoise : Tendsto (fun x => heat A hA hp (tau x) (f x-f x0))
      (𝓝[S] x0) (𝓝 0) :=
    squeeze_zero_norm (fun x => heat_norm_le A hA hp (tau x) (f x-f x0)) hsmall
  have hfixed := ((heat_continuousOn A hA hp t ht (f x0)).comp htau hrange) x0 hx0
  simpa only [Function.comp_apply,_root_.map_sub,sub_add_cancel,zero_add] using hnoise.add hfixed

def timeSquare (t : ℝ) : Set (ℝ × ℝ) := Set.Icc 0 t ×ˢ Set.Icc 0 t

def triangleCut (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  if p.2 ≤ p.1 then f p else 0

theorem triangleCut_integrable (t : ℝ) (f : ℝ × ℝ → E)
    (hf : ContinuousOn f (timeSquare t)) :
    Integrable (triangleCut f)
      ((volume.restrict (Set.Icc 0 t)).prod (volume.restrict (Set.Icc 0 t))) := by
  have hi : Integrable f
      ((volume.restrict (Set.Icc 0 t)).prod (volume.restrict (Set.Icc 0 t))) := by
    rw [Measure.prod_restrict]
    exact hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simpa only [triangleCut,Set.indicator_apply,Set.mem_setOf_eq] using
    hi.indicator (measurableSet_le measurable_snd measurable_fst)

theorem triangleCut_lower_slice (t : ℝ) (f : ℝ × ℝ → E)
    (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
    (∫ v in Set.Icc 0 t,triangleCut f (u,v)) =
      ∫ v in (0:ℝ)..u,f (u,v) := by
  change (∫ v in Set.Icc 0 t,(Set.Iic u).indicator (fun v => f (u,v)) v) = _
  rw [setIntegral_indicator measurableSet_Iic]
  have he : Set.Icc 0 t ∩ Set.Iic u = Set.Icc 0 u := by
    ext v
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Iic]
    constructor
    · rintro ⟨⟨hv0,_⟩,hvu⟩
      exact ⟨hv0,hvu⟩
    · rintro ⟨hv0,hvu⟩
      exact ⟨⟨hv0,hvu.trans hu.2⟩,hvu⟩
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu.1]

theorem triangleCut_upper_slice (t : ℝ) (f : ℝ × ℝ → E)
    (v : ℝ) (hv : v ∈ Set.Icc 0 t) :
    (∫ u in Set.Icc 0 t,triangleCut f (u,v)) =
      ∫ u in v..t,f (u,v) := by
  change (∫ u in Set.Icc 0 t,(Set.Ici v).indicator (fun u => f (u,v)) u) = _
  rw [setIntegral_indicator measurableSet_Ici]
  have he : Set.Icc 0 t ∩ Set.Ici v = Set.Icc v t := by
    ext u
    simp only [Set.mem_inter_iff,Set.mem_Icc,Set.mem_Ici]
    constructor
    · rintro ⟨⟨_,hut⟩,hvu⟩
      exact ⟨hvu,hut⟩
    · rintro ⟨hvu,hut⟩
      exact ⟨⟨hv.1.trans hvu,hut⟩,hvu⟩
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hv.2]

theorem triangle_slices_integrable (t : ℝ) (ht : 0 ≤ t) (f : ℝ × ℝ → E)
    (hf : ContinuousOn f (timeSquare t)) :
    IntervalIntegrable (fun u => ∫ v in (0:ℝ)..u,f (u,v)) volume 0 t ∧
    IntervalIntegrable (fun v => ∫ u in v..t,f (u,v)) volume 0 t := by
  have hi := triangleCut_integrable t f hf
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
    exact hi.integral_prod_left.congr
      ((ae_restrict_mem measurableSet_Icc).mono (fun u hu => triangleCut_lower_slice t f u hu))
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2
    exact hi.integral_prod_right.congr
      ((ae_restrict_mem measurableSet_Icc).mono (fun v hv => triangleCut_upper_slice t f v hv))

theorem triangle_reorder (t : ℝ) (ht : 0 ≤ t) (f : ℝ × ℝ → E)
    (hf : ContinuousOn f (timeSquare t)) :
    (∫ v in (0:ℝ)..t,∫ u in v..t,f (u,v)) =
      ∫ u in (0:ℝ)..t,∫ v in (0:ℝ)..u,f (u,v) := by
  have hi := triangleCut_integrable t f hf
  calc
    _ = ∫ v in Set.Icc 0 t,∫ u in Set.Icc 0 t,triangleCut f (u,v) := by
      rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc
        (fun v hv => (triangleCut_upper_slice t f v hv).symm)
    _ = ∫ u in Set.Icc 0 t,∫ v in Set.Icc 0 t,triangleCut f (u,v) :=
      (integral_integral_swap (f := fun u v => triangleCut f (u,v)) hi).symm
    _ = _ := by
      rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc
        (fun u hu => triangleCut_lower_slice t f u hu)

def squareKernel (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t : ℝ) (y : E) (p : ℝ × ℝ) : E :=
  heat A hA hp (t-p.1) (K (heat A hA hp (max 0 (p.1-p.2))
    (L (heat A hA hp p.2 y))))

theorem squareKernel_continuousOn (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t : ℝ) (ht : 0 ≤ t) (y : E) :
    ContinuousOn (squareKernel A hA hp K L t y) (timeSquare t) := by
  apply heat_parameter_continuousOn A hA hp t ht (timeSquare t) (fun p => t-p.1)
    (continuous_const.sub continuous_fst).continuousOn
    (fun p hp => ⟨by linarith [hp.1.2],by linarith [hp.1.1]⟩)
  apply K.continuous.comp_continuousOn
  apply heat_parameter_continuousOn A hA hp t ht (timeSquare t)
    (fun p => max 0 (p.1-p.2))
    (continuous_const.max (continuous_fst.sub continuous_snd)).continuousOn
    (fun p hp => ⟨le_max_left _ _,max_le ht (by linarith [hp.1.2,hp.2.1])⟩)
  apply L.continuous.comp_continuousOn
  exact heat_parameter_continuousOn A hA hp t ht (timeSquare t) Prod.snd
    continuous_snd.continuousOn (fun p hp => hp.2) (fun _ => y) continuous_const.continuousOn

theorem squareKernel_ordered (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t : ℝ) (y : E) (u v : ℝ) (hvu : v ≤ u) :
    squareKernel A hA hp K L t y (u,v) =
      heat A hA hp (t-u) (K (heat A hA hp (u-v) (L (heat A hA hp v y)))) := by
  simp only [squareKernel,max_eq_right (sub_nonneg.mpr hvu)]

def leftNested (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E) (t : ℝ) (y : E) (s : ℝ) : E :=
  ∫ r in (0:ℝ)..s,heat A hA hp r
    (K (heat A hA hp (s-r) (L (heat A hA hp (t-s) y))))

def rightNested (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E) (t : ℝ) (y : E) (s : ℝ) : E :=
  ∫ r in (0:ℝ)..(t-s),heat A hA hp s
    (L (heat A hA hp r (K (heat A hA hp (t-s-r) y))))

theorem leftNested_reflect (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t s : ℝ) (hs : 0 ≤ s) (y : E) :
    leftNested A hA hp K L t y s =
      ∫ u in (t-s)..t,squareKernel A hA hp K L t y (u,t-s) := by
  calc
    _ = ∫ r in (0:ℝ)..s,squareKernel A hA hp K L t y (t-r,t-s) := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Set.Icc 0 s := Set.uIcc_of_le hs ▸ hr
      dsimp only
      rw [squareKernel_ordered _ _ _ _ _ _ _ _ _ (by linarith [hr'.2])]
      rw [show t-(t-r) = r by ring,show (t-r)-(t-s) = s-r by ring]
    _ = _ := by
      simpa only [sub_zero] using
        (intervalIntegral.integral_comp_sub_left
          (fun u => squareKernel A hA hp K L t y (u,t-s)) t (a := 0) (b := s))

theorem rightNested_reflect (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t s : ℝ) (hst : s ≤ t) (y : E) :
    rightNested A hA hp K L t y s =
      ∫ v in (0:ℝ)..(t-s),squareKernel A hA hp L K t y (t-s,v) := by
  calc
    _ = ∫ r in (0:ℝ)..(t-s),squareKernel A hA hp L K t y (t-s,t-s-r) := by
      apply intervalIntegral.integral_congr
      intro r hr
      have hr' : r ∈ Set.Icc 0 (t-s) := Set.uIcc_of_le (sub_nonneg.mpr hst) ▸ hr
      dsimp only
      rw [squareKernel_ordered _ _ _ _ _ _ _ _ _ (by linarith [hr'.1])]
      rw [show t-(t-s) = s by ring,show (t-s)-(t-s-r) = r by ring]
    _ = _ := by
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left
          (fun v => squareKernel A hA hp L K t y (t-s,v)) (t-s)
          (a := 0) (b := t-s))

theorem nested_integrable (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t : ℝ) (ht : 0 ≤ t) (y : E) :
    IntervalIntegrable (leftNested A hA hp K L t y) volume 0 t ∧
    IntervalIntegrable (rightNested A hA hp K L t y) volume 0 t := by
  have hleft := (triangle_slices_integrable t ht _
    (squareKernel_continuousOn A hA hp K L t ht y)).2
  have hright := (triangle_slices_integrable t ht _
    (squareKernel_continuousOn A hA hp L K t ht y)).1
  constructor
  · have hi : IntervalIntegrable
        (fun s => ∫ u in (t-s)..t,squareKernel A hA hp K L t y (u,t-s)) volume 0 t := by
      simpa only [sub_zero,sub_self] using (hleft.comp_sub_left t).symm
    apply hi.congr
    intro s hs
    have hs' : s ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hs
    exact (leftNested_reflect A hA hp K L t s hs'.1 y).symm
  · have hi : IntervalIntegrable
        (fun s => ∫ v in (0:ℝ)..(t-s),squareKernel A hA hp L K t y (t-s,v)) volume 0 t := by
      simpa only [sub_zero,sub_self] using (hright.comp_sub_left t).symm
    apply hi.congr
    intro s hs
    have hs' : s ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hs
    exact (rightNested_reflect A hA hp K L t s hs'.2 y).symm

theorem leftNested_ordered (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t : ℝ) (ht : 0 ≤ t) (y : E) :
    (∫ s in (0:ℝ)..t,leftNested A hA hp K L t y s) =
      ∫ u in (0:ℝ)..t,∫ v in (0:ℝ)..u,
        heat A hA hp (t-u) (K (heat A hA hp (u-v) (L (heat A hA hp v y)))) := by
  calc
    _ = ∫ s in (0:ℝ)..t,∫ u in (t-s)..t,
        squareKernel A hA hp K L t y (u,t-s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact leftNested_reflect A hA hp K L t s (by
        have hs' : s ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ hs
        exact hs'.1) y
    _ = ∫ v in (0:ℝ)..t,∫ u in v..t,squareKernel A hA hp K L t y (u,v) := by
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left
          (fun v => ∫ u in v..t,squareKernel A hA hp K L t y (u,v)) t
          (a := 0) (b := t))
    _ = ∫ u in (0:ℝ)..t,∫ v in (0:ℝ)..u,
        squareKernel A hA hp K L t y (u,v) :=
      triangle_reorder t ht _ (squareKernel_continuousOn A hA hp K L t ht y)
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ hu
      apply intervalIntegral.integral_congr
      intro v hv
      have hv' : v ∈ Set.Icc 0 u := Set.uIcc_of_le hu'.1 ▸ hv
      exact squareKernel_ordered A hA hp K L t y u v hv'.2

theorem rightNested_ordered (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t : ℝ) (ht : 0 ≤ t) (y : E) :
    (∫ s in (0:ℝ)..t,rightNested A hA hp K L t y s) =
      ∫ u in (0:ℝ)..t,∫ v in (0:ℝ)..u,
        heat A hA hp (t-u) (L (heat A hA hp (u-v) (K (heat A hA hp v y)))) := by
  calc
    _ = ∫ s in (0:ℝ)..t,∫ v in (0:ℝ)..(t-s),
        squareKernel A hA hp L K t y (t-s,v) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact rightNested_reflect A hA hp K L t s (by
        have hs' : s ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ hs
        exact hs'.2) y
    _ = ∫ u in (0:ℝ)..t,∫ v in (0:ℝ)..u,
        squareKernel A hA hp L K t y (u,v) := by
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left
          (fun u => ∫ v in (0:ℝ)..u,squareKernel A hA hp L K t y (u,v)) t
          (a := 0) (b := t))
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro u hu
      have hu' : u ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ hu
      apply intervalIntegral.integral_congr
      intro v hv
      have hv' : v ∈ Set.Icc 0 u := Set.uIcc_of_le hu'.1 ▸ hv
      exact squareKernel_ordered A hA hp L K t y u v hv'.2

theorem twoArmResponse_nested (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (y : E) :
    twoArmResponse A hA hp K L t s hs hst y =
      -(leftNested A hA hp K L t y s)-rightNested A hA hp K L t y s := by
  let hm := (heat A hA hp s).comp L
  have hmove := hm.intervalIntegral_comp_comm
    (frozenIntegrand_integrable A hA hp (t-s) (sub_nonneg.mpr hst) K y)
  simpa only [twoArmResponse,ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.neg_apply,frozenLinear_apply,frozenVector,frozenIntegrand,
    _root_.map_neg,ContinuousLinearMap.comp_apply,hm,leftNested,rightNested,sub_eq_add_neg] using
    congrArg (fun z : E =>
      -(leftNested A hA hp K L t y s)-z) hmove.symm

theorem secondOrderedRecovery (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t : ℝ) (ht : 0 ≤ t) (y : E) :
    -(∫ s in (0:ℝ)..t,if h : s ∈ Set.Icc 0 t then
      twoArmResponse A hA hp K L t s h.1 h.2 y else 0) =
      (∫ u in (0:ℝ)..t,∫ v in (0:ℝ)..u,
        heat A hA hp (t-u) (K (heat A hA hp (u-v) (L (heat A hA hp v y)))))+
      (∫ u in (0:ℝ)..t,∫ v in (0:ℝ)..u,
        heat A hA hp (t-u) (L (heat A hA hp (u-v) (K (heat A hA hp v y))))) := by
  have hi := nested_integrable A hA hp K L t ht y
  have he : (∫ s in (0:ℝ)..t,if h : s ∈ Set.Icc 0 t then
        twoArmResponse A hA hp K L t s h.1 h.2 y else 0) =
      ∫ s in (0:ℝ)..t,-(leftNested A hA hp K L t y s)-
        rightNested A hA hp K L t y s := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : s ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ hs
    dsimp only
    rw [dif_pos hs']
    exact twoArmResponse_nested A hA hp K L t s hs'.1 hs'.2 y
  rw [he]
  calc
    _ = -((∫ s in (0:ℝ)..t,-leftNested A hA hp K L t y s)-
        (∫ s in (0:ℝ)..t,rightNested A hA hp K L t y s)) :=
      congrArg Neg.neg (intervalIntegral.integral_sub hi.1.neg hi.2)
    _ = _ := by
      rw [intervalIntegral.integral_neg,
        leftNested_ordered A hA hp K L t ht y,
        rightNested_ordered A hA hp K L t ht y]
      abel

end FullHilbert

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeRetainedSecondOrderedRecovery
