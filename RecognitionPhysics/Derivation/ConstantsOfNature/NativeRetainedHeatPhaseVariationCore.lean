import RecognitionPhysics.Derivation.ConstantsOfNature.NativeRetainedStrongDuhamelCore
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeRetainedHeatPhaseVariation

open Filter MeasureTheory LinearPMap
open RecognitionPhysics.Derivation.Foundation NativePhotonCoupledOperator
open NativeFullSourceEuclideanKernel NativeRetainedHeatDuhamel
open NativeRetainedStrongDuhamel
open scoped Topology InnerProductSpace BigOperators

section FullHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

def frozenIntegrand (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (V : E →L[ℂ] E) (y : E) (s : ℝ) : E :=
  heat A hA hp s (V (heat A hA hp (t-s) y))

theorem frozenIntegrand_continuousOn (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (V : E →L[ℂ] E) (y : E) :
    ContinuousOn (frozenIntegrand A hA hp t V y) (Set.Icc 0 t) := by
  apply heat_curve_continuousOn A hA hp t ht
  apply V.continuous.comp_continuousOn
  exact (heat_continuousOn A hA hp t ht y).comp
    (continuous_const.sub continuous_id).continuousOn
    (fun s (hs : s ∈ Set.Icc 0 t) =>
      show t-s ∈ Set.Icc 0 t from ⟨sub_nonneg.mpr hs.2,by linarith [hs.1]⟩)

theorem frozenIntegrand_integrable (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (V : E →L[ℂ] E) (y : E) :
    IntervalIntegrable (frozenIntegrand A hA hp t V y) volume 0 t :=
  (frozenIntegrand_continuousOn A hA hp t ht V y).intervalIntegrable_of_Icc ht

def frozenVector (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (V : E →L[ℂ] E) (y : E) : E :=
  ∫ s in (0:ℝ)..t,frozenIntegrand A hA hp t V y s

theorem frozenVector_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (V : E →L[ℂ] E) (y : E) :
    ‖frozenVector A hA hp t V y‖ ≤ t*‖V‖*‖y‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s (_ : s ∈ Set.uIoc 0 t) =>
      (heat_norm_le A hA hp s _).trans
        ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (heat_norm_le A hA hp (t-s) y) (norm_nonneg V))))
  simpa only [frozenVector,sub_zero,abs_of_nonneg ht,mul_assoc,mul_comm,mul_left_comm] using h

theorem frozenVector_add_vector (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (V : E →L[ℂ] E) (x y : E) :
    frozenVector A hA hp t V (x+y) =
      frozenVector A hA hp t V x+frozenVector A hA hp t V y := by
  simpa only [frozenVector,frozenIntegrand,_root_.map_add] using
    intervalIntegral.integral_add (frozenIntegrand_integrable A hA hp t ht V x)
      (frozenIntegrand_integrable A hA hp t ht V y)

theorem frozenVector_smul_vector (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (V : E →L[ℂ] E) (c : ℂ) (y : E) :
    frozenVector A hA hp t V (c • y) = c • frozenVector A hA hp t V y := by
  simp only [frozenVector,frozenIntegrand,_root_.map_smul,intervalIntegral.integral_smul]

def frozenOperator (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (V : E →L[ℂ] E) : E →L[ℂ] E :=
  ({ toFun := frozenVector A hA hp t V
     map_add' := frozenVector_add_vector A hA hp t ht V
     map_smul' := frozenVector_smul_vector A hA hp t V } : E →ₗ[ℂ] E).mkContinuous
    (t*‖V‖) (fun y => frozenVector_norm A hA hp t ht V y)

theorem frozenOperator_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (V : E →L[ℂ] E) :
    ‖frozenOperator A hA hp t ht V‖ ≤ t*‖V‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ht (norm_nonneg V))
  exact frozenVector_norm A hA hp t ht V

theorem frozenOperator_add (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (V W : E →L[ℂ] E) :
    frozenOperator A hA hp t ht (V+W) =
      frozenOperator A hA hp t ht V+frozenOperator A hA hp t ht W := by
  apply ContinuousLinearMap.ext
  intro y
  change frozenVector A hA hp t (V+W) y =
    frozenVector A hA hp t V y+frozenVector A hA hp t W y
  simpa only [frozenVector,frozenIntegrand,ContinuousLinearMap.add_apply,_root_.map_add] using
    intervalIntegral.integral_add (frozenIntegrand_integrable A hA hp t ht V y)
      (frozenIntegrand_integrable A hA hp t ht W y)

theorem frozenOperator_smul (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (c : ℂ) (V : E →L[ℂ] E) :
    frozenOperator A hA hp t ht (c • V) = c • frozenOperator A hA hp t ht V := by
  apply ContinuousLinearMap.ext
  intro y
  change frozenVector A hA hp t (c • V) y = c • frozenVector A hA hp t V y
  simp only [frozenVector,frozenIntegrand,ContinuousLinearMap.smul_apply,_root_.map_smul,
    intervalIntegral.integral_smul]

def frozenLinear (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) :
    (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  ({ toFun := frozenOperator A hA hp t ht
     map_add' := frozenOperator_add A hA hp t ht
     map_smul' := frozenOperator_smul A hA hp t ht } :
      (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E)).mkContinuous t
    (fun V => frozenOperator_norm A hA hp t ht V)

theorem frozenLinear_apply (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (V : E →L[ℂ] E) (y : E) :
    frozenLinear A hA hp t ht V y = frozenVector A hA hp t V y := rfl

theorem first_remainder_vector (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t : ℝ) (ht : 0 ≤ t) (y : E) :
    heat (boundedPerturb A V) hB hpB t y-heat A hA hp t y+
      frozenLinear A hA hp t ht V y =
        -(∫ s in (0:ℝ)..t,heat A hA hp s
          (V (heat (boundedPerturb A V) hB hpB (t-s) y-heat A hA hp (t-s) y))) := by
  rw [strong_duhamel A hA hp V hB hpB t ht y,frozenLinear_apply]
  rw [show (∫ s in (0:ℝ)..t,heat A hA hp s
      (V (heat (boundedPerturb A V) hB hpB (t-s) y-heat A hA hp (t-s) y))) =
        duhamelVector A hA hp V hB hpB t y-frozenVector A hA hp t V y by
    simpa only [duhamelVector,insertionVector,frozenVector,frozenIntegrand,_root_.map_sub] using
      intervalIntegral.integral_sub (insertionVector_integrable A hA hp V hB hpB t ht y)
        (frozenIntegrand_integrable A hA hp t ht V y)]
  change -duhamelVector A hA hp V hB hpB t y + frozenVector A hA hp t V y =
    -(duhamelVector A hA hp V hB hpB t y - frozenVector A hA hp t V y)
  abel

theorem first_remainder_vector_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V))
    (t : ℝ) (ht : 0 ≤ t) (y : E) :
    ‖heat (boundedPerturb A V) hB hpB t y-heat A hA hp t y+
      frozenLinear A hA hp t ht V y‖ ≤ t^2*‖V‖^2*‖y‖ := by
  rw [first_remainder_vector A hA hp V hB hpB t ht y,norm_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := t*‖V‖^2*‖y‖) (fun s hs => by
      have hs' : s ∈ Set.Icc 0 t := Set.uIcc_of_le ht ▸ Set.uIoc_subset_uIcc hs
      have hd := strong_duhamel_bound A hA hp V hB hpB (t-s)
        (sub_nonneg.mpr hs'.2) y
      calc
        ‖heat A hA hp s (V (_-_))‖ ≤ ‖V‖*‖heat (boundedPerturb A V) hB hpB (t-s) y-
            heat A hA hp (t-s) y‖ :=
          (heat_norm_le A hA hp s _).trans (V.le_opNorm _)
        _ ≤ ‖V‖*((t-s)*‖V‖*‖y‖) := mul_le_mul_of_nonneg_left hd (norm_nonneg V)
        _ ≤ t*‖V‖^2*‖y‖ := by
          have hst : t-s ≤ t := by linarith [hs'.1]
          nlinarith [mul_le_mul_of_nonneg_right hst
            (mul_nonneg (sq_nonneg ‖V‖) (norm_nonneg y))])
  simpa only [sub_zero,abs_of_nonneg ht,pow_two,mul_assoc,mul_left_comm,mul_comm] using h

theorem first_remainder_operator_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (V : E →L[ℂ] E)
    (hB : IsSelfAdjoint (boundedPerturb A V))
    (hpB : PositiveOnDomain (boundedPerturb A V)) (t : ℝ) (ht : 0 ≤ t) :
    ‖heat (boundedPerturb A V) hB hpB t-heat A hA hp t+
      frozenLinear A hA hp t ht V‖ ≤ t^2*‖V‖^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sq_nonneg t) (sq_nonneg ‖V‖))
  intro y
  exact first_remainder_vector_norm A hA hp V hB hpB t ht y

theorem heat_path_hasDerivAt (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (V : ℝ → E →L[ℂ] E)
    (hB : ∀ q,IsSelfAdjoint (boundedPerturb A (V q)))
    (hpB : ∀ q,PositiveOnDomain (boundedPerturb A (V q)))
    (q0 : ℝ) (hzero : V q0=0) (K : E →L[ℂ] E) (hV : HasDerivAt V K q0)
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivAt (fun q => heat (boundedPerturb A (V q)) (hB q) (hpB q) t)
      (-(frozenLinear A hA hp t ht K)) q0 := by
  let F := frozenLinear A hA hp t ht
  let H := fun q => heat (boundedPerturb A (V q)) (hB q) (hpB q) t
  have hz : H q0=heat A hA hp t := by
    simp only [H,hzero,boundedPerturb_zero_eq]
  have hlin : HasDerivAt (fun q => heat A hA hp t-F (V q)) (-F K) q0 :=
    by
      simpa only [zero_sub] using
        (hasDerivAt_const q0 (heat A hA hp t)).sub
          ((F.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt q0 hV)
  have hvbig : V =O[𝓝 q0] (fun q => q-q0) := by
    simpa only [hzero,sub_zero] using hV.isBigO_sub
  have hvsmall : (fun q => ‖V q‖) =o[𝓝 q0] (fun _ => (1:ℝ)) := by
    apply (Asymptotics.isLittleO_one_iff ℝ).mpr
    simpa only [hzero,norm_zero] using hV.continuousAt.norm.tendsto
  have hvsq : (fun q => ‖V q‖*‖V q‖) =o[𝓝 q0] (fun q => q-q0) := by
    simpa only [mul_one] using hvbig.norm_left.mul_isLittleO hvsmall
  have hrem : (fun q => H q-heat A hA hp t+F (V q)) =o[𝓝 q0] (fun q => q-q0) := by
    apply (Asymptotics.IsBigO.of_bound (t^2) (Filter.Eventually.of_forall
      (fun q => ?_))).trans_isLittleO hvsq
    simpa only [H,F,Real.norm_eq_abs,abs_mul,abs_norm,pow_two,mul_assoc] using
      first_remainder_operator_norm A hA hp (V q) (hB q) (hpB q) t ht
  rw [hasDerivAt_iff_isLittleO] at hlin ⊢
  convert hrem.add hlin using 1
  ext q
  simp only [H,hzero,boundedPerturb_zero_eq,F,_root_.map_zero,sub_zero]
  abel

theorem heat_path_derivative_apply (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (K : E →L[ℂ] E) (y : E) :
    (-(frozenLinear A hA hp t ht K)) y =
      -(∫ s in (0:ℝ)..t,heat A hA hp s (K (heat A hA hp (t-s) y))) := rfl

theorem heat_operator_norm_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) : ‖heat A hA hp t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  simpa only [one_mul] using heat_norm_le A hA hp t y

def twoArmResponse (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : E →L[ℂ] E :=
  (-(frozenLinear A hA hp s hs K))*L*heat A hA hp (t-s)+
    heat A hA hp s*L*(-(frozenLinear A hA hp (t-s) (sub_nonneg.mpr hst) K))

theorem twoArmResponse_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K L : E →L[ℂ] E)
    (t s : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖twoArmResponse A hA hp K L t s hs hst‖ ≤ t*‖K‖*‖L‖ := by
  have hfs : ‖frozenLinear A hA hp s hs K‖ ≤ s*‖K‖ :=
    frozenOperator_norm A hA hp s hs K
  have hfr : ‖frozenLinear A hA hp (t-s) (sub_nonneg.mpr hst) K‖ ≤ (t-s)*‖K‖ :=
    frozenOperator_norm A hA hp (t-s) (sub_nonneg.mpr hst) K
  unfold twoArmResponse
  calc
    _ ≤ ‖(-(frozenLinear A hA hp s hs K))*L*heat A hA hp (t-s)‖+
        ‖heat A hA hp s*L*(-(frozenLinear A hA hp (t-s) (sub_nonneg.mpr hst) K))‖ :=
      norm_add_le _ _
    _ ≤ (s*‖K‖)*‖L‖*1+1*‖L‖*((t-s)*‖K‖) := by
      apply add_le_add
      · apply (norm_mul_le _ _).trans
        apply mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (by simpa only [norm_neg] using hfs) (norm_nonneg L)))
          (heat_operator_norm_le A hA hp (t-s)) (norm_nonneg _)
          (mul_nonneg (mul_nonneg hs (norm_nonneg K)) (norm_nonneg L))
      · apply (norm_mul_le _ _).trans
        apply mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (heat_operator_norm_le A hA hp s) (norm_nonneg L)))
          (by simpa only [norm_neg] using hfr) (norm_nonneg _)
          (mul_nonneg zero_le_one (norm_nonneg L))
    _ = _ := by ring

theorem insertionWord4_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (K : Fin 4 → E →L[ℂ] E)
    (sigma : Equiv.Perm (Fin 4)) (M : ℝ) (hM : 0 ≤ M)
    (hK : ∀ j,‖K j‖ ≤ M) (t s1 s2 s3 s4 : ℝ) (y : E) :
    ‖insertionWord4 A hA hp K sigma t s1 s2 s3 s4 y‖ ≤ M^4*‖y‖ := by
  unfold insertionWord4
  calc
    _ ≤ M*(M*(M*(M*‖y‖))) := by
      apply (heat_norm_le A hA hp (t-s1) _).trans
      apply ((K (sigma 0)).le_opNorm _).trans
      apply mul_le_mul (hK _) _ (norm_nonneg _) hM
      apply (heat_norm_le A hA hp (s1-s2) _).trans
      apply ((K (sigma 1)).le_opNorm _).trans
      apply mul_le_mul (hK _) _ (norm_nonneg _) hM
      apply (heat_norm_le A hA hp (s2-s3) _).trans
      apply ((K (sigma 2)).le_opNorm _).trans
      apply mul_le_mul (hK _) _ (norm_nonneg _) hM
      apply (heat_norm_le A hA hp (s3-s4) _).trans
      apply ((K (sigma 3)).le_opNorm _).trans
      exact mul_le_mul (hK _) (heat_norm_le A hA hp s4 y) (norm_nonneg _) hM
    _ = _ := by ring

theorem permutation_count : Fintype.card (Equiv.Perm (Fin 4))=24 := by
  simp only [Fintype.card_perm,Fintype.card_fin]
  norm_num

theorem derivative_aestronglyMeasurable (F : ℝ → ℝ → E) (G : ℝ → E)
    (q0 : ℝ) (μ : Measure ℝ) (hF : ∀ q,AEStronglyMeasurable (F q) μ)
    (hd : ∀ᵐ s ∂μ,HasDerivAt (fun q => F q s) (G s) q0) :
    AEStronglyMeasurable G μ := by
  let d : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hdlim : Tendsto d atTop (𝓝[≠] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Filter.Eventually.of_forall ?_⟩
    intro n
    change d n ≠ 0
    dsimp [d]
    positivity
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n s => (d n)⁻¹ • (F (q0+d n) s-F q0 s))
  · intro n
    exact ((hF (q0+d n)).sub (hF q0)).const_smul ((d n)⁻¹)
  · filter_upwards [hd] with s hs
    exact hs.tendsto_slope_zero.comp hdlim

theorem interval_parameter_derivative (F G : ℝ → ℝ → E)
    (q0 t C : ℝ) (hC : 0 ≤ C)
    (hm : ∀ q,AEStronglyMeasurable (F q) (volume.restrict (Set.uIoc 0 t)))
    (hi : IntervalIntegrable (F q0) volume 0 t)
    (hd : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 t),∀ q,HasDerivAt (fun z => F z s) (G q s) q)
    (hb : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 t),∀ q,‖G q s‖ ≤ C) :
    HasDerivAt (fun q => ∫ s in (0:ℝ)..t,F q s) (∫ s in (0:ℝ)..t,G q0 s) q0 := by
  let L : E →L[ℝ] (ℝ →L[ℝ] E) := ContinuousLinearMap.smulRightL ℝ ℝ E 1
  have hgm := derivative_aestronglyMeasurable F (G q0) q0 _ hm
    (hd.mono fun s hs => hs q0)
  have hgl := L.continuous.comp_aestronglyMeasurable hgm
  have hlip : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 t),
      LipschitzOnWith (Real.nnabs C) (fun q => F q s) (Metric.ball q0 1) := by
    filter_upwards [hd,hb] with s hs hb
    apply (convex_ball q0 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun q _ => (hs q).hasDerivWithinAt)
    intro q _
    rw [← NNReal.coe_le_coe,coe_nnnorm,Real.coe_nnabs]
    exact (hb q).trans (le_abs_self C)
  have hh := hasFDerivAt_integral_of_dominated_loc_of_lip_interval
    (F := F) (F' := fun s => L (G q0 s)) (bound := fun _ => C)
    (x₀ := q0) (a := 0) (b := t) (μ := volume) zero_lt_one
    (Filter.Eventually.of_forall hm) hi hgl hlip intervalIntegrable_const
    (hd.mono fun s hs => by simpa only [L] using (hs q0).hasFDerivAt)
  convert hh.2.hasDerivAt using 1
  rw [ContinuousLinearMap.intervalIntegral_apply hh.1]
  simp [L]

def evaluateOperator (y : E) : (E →L[ℂ] E) →L[ℂ] E :=
  ({ toFun := fun V => V y
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : (E →L[ℂ] E) →ₗ[ℂ] E).mkContinuous ‖y‖
    (fun V => by simpa only [mul_comm] using V.le_opNorm y)

end FullHilbert

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeRetainedHeatPhaseVariation
