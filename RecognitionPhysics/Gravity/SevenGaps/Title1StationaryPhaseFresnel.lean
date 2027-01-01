import Mathlib

namespace RecognitionPhysics
namespace Gravity
namespace SevenGaps
namespace Title1StationaryPhaseFresnel

open MeasureTheory Complex Filter Topology

noncomputable section

section Defs

variable {ι : Type*} [Fintype ι]

def quadForm (lam : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, lam i * x i ^ 2

def pairing (ξ x : ι → ℝ) : ℝ := ∑ i, ξ i * x i

def synth (g : (ι → ℝ) → ℂ) (x : ι → ℝ) : ℂ := ∫ ξ, g ξ * cexp (I * (pairing ξ x : ℂ))

def dualPhase (lam : ι → ℝ) (ξ : ι → ℝ) : ℝ := ∑ i, ξ i ^ 2 / (2 * lam i)

def oscInt (lam : ι → ℝ) (a : ℝ) (u : (ι → ℝ) → ℂ) : ℂ :=
  ∫ x, cexp (I * ((a / 2 * quadForm lam x : ℝ) : ℂ)) * u x

def fresnelFactor (a l : ℝ) : ℂ := (2 * Real.pi * I / ((a * l : ℝ) : ℂ)) ^ (1 / 2 : ℂ)

def fresnelConst (lam : ι → ℝ) : ℂ := ∏ i, fresnelFactor 1 (lam i)

end Defs

theorem ofReal_mul_cpow {r : ℝ} (hr : 0 ≤ r) (z w : ℂ) :
    ((r : ℂ) * z) ^ w = (r : ℂ) ^ w * z ^ w := by
  rcases hr.lt_or_eq with hr | hr
  · rcases eq_or_ne z 0 with hz | hz
    · subst hz
      rcases eq_or_ne w 0 with hw | hw
      · simp [hw]
      · simp [zero_cpow hw]
    · have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') hz
      rw [cpow_def_of_ne_zero hrz, cpow_def_of_ne_zero (by exact_mod_cast hr.ne'),
        cpow_def_of_ne_zero hz, log_ofReal_mul hr hz, ← Complex.exp_add,
        ← ofReal_log hr.le]
      ring_nf
  · subst hr
    rcases eq_or_ne w 0 with hw | hw
    · simp [hw]
    · simp [zero_cpow hw]

theorem ofReal_cpow_half {r : ℝ} (hr : 0 ≤ r) : (r : ℂ) ^ (1 / 2 : ℂ) = ((√r : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hr]
  norm_num

def regB (a l ε : ℝ) : ℂ := (ε : ℂ) - I * ((a * l / 2 : ℝ) : ℂ)

theorem regB_re (a l ε : ℝ) : (regB a l ε).re = ε := by simp [regB]

theorem regB_im (a l ε : ℝ) : (regB a l ε).im = -(a * l / 2) := by simp [regB]

theorem regB_ne_zero {a l : ℝ} (hal : a * l ≠ 0) (ε : ℝ) : regB a l ε ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [regB_im, Complex.zero_im] at this
  exact hal (by linarith)

theorem pi_div_regB_zero {a l : ℝ} (hal : a * l ≠ 0) :
    (Real.pi : ℂ) / regB a l 0 = 2 * Real.pi * I / ((a * l : ℝ) : ℂ) := by
  have h : ((a * l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hal
  simp only [regB, ofReal_zero, zero_sub]
  push_cast at h ⊢
  field_simp
  ring_nf
  rw [I_sq]
  ring

theorem gauss_exponent_zero {a l : ℝ} (hal : a * l ≠ 0) (ξ : ℝ) :
    (I * (ξ : ℂ)) ^ 2 / (4 * regB a l 0) = -(I * ((ξ ^ 2 / (2 * l) / a : ℝ) : ℂ)) := by
  have ha : (a : ℂ) ≠ 0 := by exact_mod_cast left_ne_zero_of_mul hal
  have hl : (l : ℂ) ≠ 0 := by exact_mod_cast right_ne_zero_of_mul hal
  simp only [regB, ofReal_zero, zero_sub]
  push_cast
  field_simp
  ring_nf

theorem pi_div_regB_zero_mem_slitPlane {a l : ℝ} (hal : a * l ≠ 0) :
    (Real.pi : ℂ) / regB a l 0 ∈ slitPlane := by
  rw [pi_div_regB_zero hal, mem_slitPlane_iff]
  right
  have h : ((a * l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hal
  rw [show (2 * Real.pi * I / ((a * l : ℝ) : ℂ)) = (((2 * Real.pi / (a * l)) : ℝ) : ℂ) * I by
    push_cast; field_simp]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  exact div_ne_zero (by positivity) hal

section Exact

variable {ι : Type*} [Fintype ι]

theorem norm_regWeight (a ε : ℝ) (lam x : ι → ℝ) :
    ‖cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2)‖ = Real.exp (-(ε * ∑ i, x i ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  have h : ∀ i, regB a (lam i) ε * (x i : ℂ) ^ 2 = regB a (lam i) ε * ((x i ^ 2 : ℝ) : ℂ) := by
    intro i; push_cast; ring
  simp only [h, neg_re, re_sum, re_mul_ofReal, regB_re, Finset.mul_sum]

theorem regWeight_zero (a : ℝ) (lam x : ι → ℝ) :
    cexp (-∑ i, regB a (lam i) 0 * (x i : ℂ) ^ 2) =
      cexp (I * ((a / 2 * quadForm lam x : ℝ) : ℂ)) := by
  congr 1
  simp only [regB, quadForm, ofReal_zero, zero_sub]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem continuous_regB (a l : ℝ) : Continuous fun ε : ℝ => regB a l ε := by
  unfold regB; fun_prop

theorem integrable_regWeight {a ε : ℝ} (hε : 0 < ε) (lam : ι → ℝ) :
    Integrable fun x : ι → ℝ => cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2) := by
  have h := GaussianFourier.integrable_cexp_neg_sum_mul_add (b := fun i => regB a (lam i) ε)
    (fun i => by rw [regB_re]; exact hε) (fun _ => 0)
  simpa using h

theorem regInt_eq {a ε : ℝ} (hε : 0 < ε) (lam : ι → ℝ) {g : (ι → ℝ) → ℂ} (hg : Integrable g) :
    ∫ x, cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2) * synth g x =
      ∫ ξ, g ξ * ∏ i, ((Real.pi : ℂ) / regB a (lam i) ε) ^ (1 / 2 : ℂ) *
        cexp ((I * (ξ i : ℂ)) ^ 2 / (4 * regB a (lam i) ε)) := by
  have hW := integrable_regWeight (a := a) hε lam
  set F : (ι → ℝ) → (ι → ℝ) → ℂ := fun x ξ =>
    cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2) * (g ξ * cexp (I * (pairing ξ x : ℂ)))
    with hFdef
  have hF : Integrable (Function.uncurry F) ((volume : Measure (ι → ℝ)).prod volume) := by
    refine Integrable.mono' (hW.norm.mul_prod hg.norm) ?_ ?_
    · have h1 : Continuous fun z : (ι → ℝ) × (ι → ℝ) =>
          cexp (-∑ i, regB a (lam i) ε * (z.1 i : ℂ) ^ 2) := by
        unfold regB; fun_prop
      have h2 : Continuous fun z : (ι → ℝ) × (ι → ℝ) => cexp (I * (pairing z.2 z.1 : ℂ)) := by
        unfold pairing; fun_prop
      exact h1.aestronglyMeasurable.mul
        ((hg.aestronglyMeasurable.comp_snd).mul h2.aestronglyMeasurable)
    · refine ae_of_all _ fun z => ?_
      simp only [Function.uncurry, F, norm_mul]
      rw [show I * (pairing z.2 z.1 : ℂ) = ((pairing z.2 z.1 : ℝ) : ℂ) * I by ring,
        norm_exp_ofReal_mul_I, mul_one]
  have hinner : ∀ ξ, ∫ x, F x ξ = g ξ * ∏ i, ((Real.pi : ℂ) / regB a (lam i) ε) ^ (1 / 2 : ℂ) *
      cexp ((I * (ξ i : ℂ)) ^ 2 / (4 * regB a (lam i) ε)) := by
    intro ξ
    have hpt : ∀ x, F x ξ = g ξ * cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2 +
        ∑ i, (I * (ξ i : ℂ)) * x i) := by
      intro x
      have hp : I * (pairing ξ x : ℂ) = ∑ i, (I * (ξ i : ℂ)) * x i := by
        unfold pairing
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [F]
      rw [hp, mul_left_comm, ← Complex.exp_add]
    simp_rw [hpt]
    rw [integral_const_mul]
    congr 1
    exact GaussianFourier.integral_cexp_neg_sum_mul_add (fun i => by rw [regB_re]; exact hε) _
  calc ∫ x, cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2) * synth g x
      = ∫ x, ∫ ξ, F x ξ := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [F, synth]
        rw [← integral_const_mul]
    _ = ∫ ξ, ∫ x, F x ξ := integral_integral_swap hF
    _ = _ := by simp_rw [hinner]

theorem norm_gaussFactor_le {a l ε : ℝ} (hε : 0 ≤ ε) (ξ : ℝ) :
    ‖cexp ((I * (ξ : ℂ)) ^ 2 / (4 * regB a l ε))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  have h : (I * (ξ : ℂ)) ^ 2 / (4 * regB a l ε) = ((-ξ ^ 2 : ℝ) : ℂ) * (4 * regB a l ε)⁻¹ := by
    rw [div_eq_mul_inv]
    congr 1
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [h, re_ofReal_mul, inv_re]
  have hre : (4 * regB a l ε).re = 4 * ε := by simp [regB]
  rw [hre]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
    (div_nonneg (by linarith) (normSq_nonneg _))

theorem norm_sqrtFactor_le {a l : ℝ} (hal : a * l ≠ 0) (ε : ℝ) :
    ‖((Real.pi : ℂ) / regB a l ε) ^ (1 / 2 : ℂ)‖ ≤ (Real.pi / (|a * l| / 2)) ^ (1 / 2 : ℝ) := by
  have hc : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hc, norm_cpow_real]
  refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpos : 0 < |a * l| / 2 := by positivity
  refine div_le_div_of_nonneg_left Real.pi_pos.le hpos ?_
  have := Complex.abs_im_le_norm (regB a l ε)
  rw [regB_im, abs_neg, abs_div, abs_two] at this
  exact this

theorem tendsto_regInt_left (a : ℝ) (lam : ι → ℝ) {u : (ι → ℝ) → ℂ} (hu : Integrable u) :
    Tendsto (fun ε : ℝ => ∫ x, cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2) * u x)
      (𝓝[>] 0) (𝓝 (oscInt lam a u)) := by
  have hlim : oscInt lam a u = ∫ x, cexp (-∑ i, regB a (lam i) 0 * (x i : ℂ) ^ 2) * u x := by
    simp only [oscInt, regWeight_zero]
  rw [hlim]
  have hc : ∀ x : ι → ℝ, Continuous fun ε : ℝ =>
      cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2) := by
    intro x; unfold regB; fun_prop
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖) ?_ ?_ hu.norm ?_
  · refine Eventually.of_forall fun ε => ?_
    have : Continuous fun x : ι → ℝ => cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2) := by
      unfold regB; fun_prop
    exact this.aestronglyMeasurable.mul hu.aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun ε hε => ae_of_all _ fun x => ?_
    rw [norm_mul, norm_regWeight]
    have h0 : Real.exp (-(ε * ∑ i, x i ^ 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (le_of_lt hε) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    calc Real.exp (-(ε * ∑ i, x i ^ 2)) * ‖u x‖ ≤ 1 * ‖u x‖ :=
          mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
      _ = ‖u x‖ := one_mul _
  · refine ae_of_all _ fun x => ?_
    exact (((hc x).tendsto 0).mono_left nhdsWithin_le_nhds).mul_const _

theorem tendsto_regInt_right {a : ℝ} {lam : ι → ℝ} (hal : ∀ i, a * lam i ≠ 0)
    {g : (ι → ℝ) → ℂ} (hg : Integrable g) :
    Tendsto (fun ε : ℝ => ∫ ξ, g ξ * ∏ i, ((Real.pi : ℂ) / regB a (lam i) ε) ^ (1 / 2 : ℂ) *
        cexp ((I * (ξ i : ℂ)) ^ 2 / (4 * regB a (lam i) ε)))
      (𝓝[>] 0) (𝓝 (∫ ξ, g ξ * ∏ i, ((Real.pi : ℂ) / regB a (lam i) 0) ^ (1 / 2 : ℂ) *
        cexp ((I * (ξ i : ℂ)) ^ 2 / (4 * regB a (lam i) 0)))) := by
  set K : ℝ := ∏ i, (Real.pi / (|a * lam i| / 2)) ^ (1 / 2 : ℝ) with hK
  have hfac : ∀ i (t : ℝ), ContinuousAt (fun ε : ℝ =>
      ((Real.pi : ℂ) / regB a (lam i) ε) ^ (1 / 2 : ℂ) *
        cexp ((I * (t : ℂ)) ^ 2 / (4 * regB a (lam i) ε))) 0 := by
    intro i t
    have hb : ContinuousAt (fun ε : ℝ => regB a (lam i) ε) 0 := (continuous_regB _ _).continuousAt
    have hb0 := regB_ne_zero (hal i) 0
    refine ContinuousAt.mul ?_ ?_
    · have hq : ContinuousAt (fun ε : ℝ => (Real.pi : ℂ) / regB a (lam i) ε) 0 :=
        continuousAt_const.div hb hb0
      exact ContinuousAt.comp (g := fun z : ℂ => z ^ (1 / 2 : ℂ))
        (f := fun ε : ℝ => (Real.pi : ℂ) / regB a (lam i) ε)
        (continuousAt_cpow_const (pi_div_regB_zero_mem_slitPlane (hal i))) hq
    · exact (continuousAt_const.div (continuousAt_const.mul hb)
        (mul_ne_zero (by norm_num) hb0)).cexp
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖g ξ‖ * K) ?_ ?_
    (hg.norm.mul_const K) ?_
  · refine eventually_nhdsWithin_of_forall fun ε hε => ?_
    have : Continuous fun ξ : ι → ℝ => ∏ i, ((Real.pi : ℂ) / regB a (lam i) ε) ^ (1 / 2 : ℂ) *
        cexp ((I * (ξ i : ℂ)) ^ 2 / (4 * regB a (lam i) ε)) := by
      refine continuous_finset_prod _ fun i _ => ?_
      exact continuous_const.mul ((continuous_const.mul
        ((continuous_ofReal.comp (continuous_apply i)))).pow 2 |>.div_const _).cexp
    exact hg.aestronglyMeasurable.mul this.aestronglyMeasurable
  · refine eventually_nhdsWithin_of_forall fun ε hε => ae_of_all _ fun ξ => ?_
    rw [norm_mul, norm_prod]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [norm_mul]
    calc ‖((Real.pi : ℂ) / regB a (lam i) ε) ^ (1 / 2 : ℂ)‖ *
          ‖cexp ((I * (ξ i : ℂ)) ^ 2 / (4 * regB a (lam i) ε))‖
        ≤ (Real.pi / (|a * lam i| / 2)) ^ (1 / 2 : ℝ) * 1 :=
          mul_le_mul (norm_sqrtFactor_le (hal i) ε) (norm_gaussFactor_le (le_of_lt hε) _)
            (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  · refine ae_of_all _ fun ξ => ?_
    refine Tendsto.const_mul _ ?_
    refine (tendsto_finset_prod _ fun i _ => ?_).mono_left nhdsWithin_le_nhds
    exact (hfac i (ξ i)).tendsto

theorem oscInt_synth {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {a : ℝ} (ha : a ≠ 0)
    {g : (ι → ℝ) → ℂ} (hg : Integrable g) (hu : Integrable (synth g)) :
    oscInt lam a (synth g) =
      (∏ i, fresnelFactor a (lam i)) * ∫ ξ, g ξ * cexp (-(I * ((dualPhase lam ξ / a : ℝ) : ℂ))) := by
  have hal : ∀ i, a * lam i ≠ 0 := fun i => mul_ne_zero ha (hlam i)
  have hL := tendsto_regInt_left a lam hu
  have hR := tendsto_regInt_right hal hg
  have heq : (fun ε : ℝ => ∫ x, cexp (-∑ i, regB a (lam i) ε * (x i : ℂ) ^ 2) * synth g x) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => ∫ ξ, g ξ * ∏ i, ((Real.pi : ℂ) / regB a (lam i) ε) ^ (1 / 2 : ℂ) *
        cexp ((I * (ξ i : ℂ)) ^ 2 / (4 * regB a (lam i) ε))) :=
    eventually_nhdsWithin_of_forall fun ε hε => regInt_eq hε lam hg
  rw [tendsto_nhds_unique (hL.congr' heq) hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only
  rw [Finset.prod_mul_distrib, mul_left_comm]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by rw [pi_div_regB_zero (hal i)]; rfl
  · congr 1
    simp_rw [gauss_exponent_zero (hal _)]
    rw [← Complex.exp_sum]
    congr 1
    simp only [dualPhase, Finset.sum_div]
    push_cast
    rw [Finset.sum_neg_distrib, Finset.mul_sum]

end Exact

section Asymptotic

variable {ι : Type*} [Fintype ι]

theorem synth_zero (g : (ι → ℝ) → ℂ) : synth g 0 = ∫ ξ, g ξ := by
  simp [synth, pairing]

theorem sqrt_mul_fresnelFactor {a : ℝ} (ha : 0 < a) (l : ℝ) :
    ((√a : ℝ) : ℂ) * fresnelFactor a l = fresnelFactor 1 l := by
  unfold fresnelFactor
  have h : 2 * (Real.pi : ℂ) * I / ((a * l : ℝ) : ℂ) =
      ((1 / a : ℝ) : ℂ) * (2 * Real.pi * I / ((1 * l : ℝ) : ℂ)) := by
    rcases eq_or_ne l 0 with hl | hl
    · simp [hl]
    · have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
      push_cast
      field_simp
  rw [h, ofReal_mul_cpow (by positivity), ofReal_cpow_half (by positivity), ← mul_assoc,
    ← ofReal_mul, ← Real.sqrt_mul ha.le, mul_one_div_cancel ha.ne', Real.sqrt_one, ofReal_one,
    one_mul]

theorem scale_prod_fresnelFactor {a : ℝ} (ha : 0 < a) (lam : ι → ℝ) :
    ((√a : ℝ) : ℂ) ^ Fintype.card ι * ∏ i, fresnelFactor a (lam i) = fresnelConst lam := by
  rw [fresnelConst, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp_rw [sqrt_mul_fresnelFactor ha]

theorem fresnelFactor_ne_zero {a l : ℝ} (hal : a * l ≠ 0) : fresnelFactor a l ≠ 0 := by
  unfold fresnelFactor
  refine cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero ?_ (by exact_mod_cast hal)))
  exact mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem fresnelConst_ne_zero {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) : fresnelConst lam ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => fresnelFactor_ne_zero (by rw [one_mul]; exact hlam i)

theorem norm_exp_neg_I_mul (r : ℝ) : ‖cexp (-(I * (r : ℂ)))‖ = 1 := by
  rw [show -(I * (r : ℂ)) = ((-r : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

theorem integrable_mul_phase {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℂ}
    (hG : Integrable G μ) {φ : α → ℝ} (hφ : Measurable φ) (a : ℝ) :
    Integrable (fun z => G z * cexp (-(I * ((φ z / a : ℝ) : ℂ)))) μ := by
  have hc : Measurable fun z => cexp (-(I * ((φ z / a : ℝ) : ℂ))) := by
    have : Measurable fun z => ((φ z / a : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (hφ.div_const a)
    exact Complex.measurable_exp.comp ((measurable_const.mul this).neg)
  refine (hG.bdd_mul (c := 1) hc.aestronglyMeasurable
    (ae_of_all _ fun z => (norm_exp_neg_I_mul _).le)).congr (ae_of_all _ fun z => ?_)
  simp only [mul_comm]

theorem tendsto_phaseInt {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℂ}
    (hG : Integrable G μ) {φ : α → ℝ} (hφ : Measurable φ) :
    Tendsto (fun a : ℝ => ∫ z, G z * cexp (-(I * ((φ z / a : ℝ) : ℂ))) ∂μ) atTop
      (𝓝 (∫ z, G z ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖G z‖) ?_ ?_ hG.norm ?_
  · exact Eventually.of_forall fun a => (integrable_mul_phase hG hφ a).aestronglyMeasurable
  · refine Eventually.of_forall fun a => ae_of_all _ fun z => ?_
    rw [norm_mul, norm_exp_neg_I_mul, mul_one]
  · refine ae_of_all _ fun z => ?_
    have h0 : Tendsto (fun a : ℝ => φ z / a) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hc : Continuous fun t : ℝ => G z * cexp (-(I * (t : ℂ))) := by fun_prop
    have := (hc.tendsto 0).comp h0
    simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at this
    exact this

theorem norm_phaseInt_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {G : α → ℂ}
    (hG : Integrable G μ) {φ : α → ℝ} (hφ : Measurable φ)
    (hG2 : Integrable (fun z => ‖G z‖ * |φ z|) μ) {a : ℝ} (ha : 0 < a) :
    ‖(∫ z, G z * cexp (-(I * ((φ z / a : ℝ) : ℂ))) ∂μ) - ∫ z, G z ∂μ‖ ≤
      (∫ z, ‖G z‖ * |φ z| ∂μ) / a := by
  rw [← integral_sub (integrable_mul_phase hG hφ a) hG, ← integral_div]
  refine norm_integral_le_of_norm_le (hG2.div_const a) (ae_of_all _ fun z => ?_)
  have h : G z * cexp (-(I * ((φ z / a : ℝ) : ℂ))) - G z =
      G z * (cexp (I * ((-(φ z / a) : ℝ) : ℂ)) - 1) := by
    push_cast; ring_nf
  rw [h, norm_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos ha]

theorem measurable_dualPhase (lam : ι → ℝ) : Measurable (dualPhase lam) := by
  have : Continuous (dualPhase lam) := by unfold dualPhase; fun_prop
  exact this.measurable

theorem tendsto_dualTerm (lam : ι → ℝ) {g : (ι → ℝ) → ℂ} (hg : Integrable g) :
    Tendsto (fun a : ℝ => ∫ ξ, g ξ * cexp (-(I * ((dualPhase lam ξ / a : ℝ) : ℂ))))
      atTop (𝓝 (∫ ξ, g ξ)) :=
  tendsto_phaseInt hg (measurable_dualPhase lam)

theorem norm_dualTerm_sub_le {lam : ι → ℝ} {a : ℝ} (ha : 0 < a) {g : (ι → ℝ) → ℂ}
    (hg : Integrable g) (hg2 : Integrable fun ξ => ‖g ξ‖ * |dualPhase lam ξ|) :
    ‖(∫ ξ, g ξ * cexp (-(I * ((dualPhase lam ξ / a : ℝ) : ℂ)))) - ∫ ξ, g ξ‖ ≤
      (∫ ξ, ‖g ξ‖ * |dualPhase lam ξ|) / a :=
  norm_phaseInt_sub_le hg (measurable_dualPhase lam) hg2 ha

theorem oscInt_scaled_eq {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {a : ℝ} (ha : 0 < a)
    {g : (ι → ℝ) → ℂ} (hg : Integrable g) (hu : Integrable (synth g)) :
    ((√a : ℝ) : ℂ) ^ Fintype.card ι * oscInt lam a (synth g) =
      fresnelConst lam * ∫ ξ, g ξ * cexp (-(I * ((dualPhase lam ξ / a : ℝ) : ℂ))) := by
  rw [oscInt_synth hlam ha.ne' hg hu, ← mul_assoc, scale_prod_fresnelFactor ha]

theorem tendsto_oscInt {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {g : (ι → ℝ) → ℂ}
    (hg : Integrable g) (hu : Integrable (synth g)) :
    Tendsto (fun a : ℝ => ((√a : ℝ) : ℂ) ^ Fintype.card ι * oscInt lam a (synth g)) atTop
      (𝓝 (fresnelConst lam * synth g 0)) := by
  rw [synth_zero]
  refine ((tendsto_dualTerm lam hg).const_mul _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (oscInt_scaled_eq hlam ha hg hu).symm

theorem oscInt_remainder {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {a : ℝ} (ha : 0 < a)
    {g : (ι → ℝ) → ℂ} (hg : Integrable g) (hu : Integrable (synth g))
    (hg2 : Integrable fun ξ => ‖g ξ‖ * |dualPhase lam ξ|) :
    ‖((√a : ℝ) : ℂ) ^ Fintype.card ι * oscInt lam a (synth g) - fresnelConst lam * synth g 0‖ ≤
      ‖fresnelConst lam‖ * ((∫ ξ, ‖g ξ‖ * |dualPhase lam ξ|) / a) := by
  rw [oscInt_scaled_eq hlam ha hg hu, synth_zero, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_dualTerm_sub_le ha hg hg2) (norm_nonneg _)

theorem oscInt_ne_zero {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {a : ℝ} (ha : 0 < a)
    {g : (ι → ℝ) → ℂ} (hg : Integrable g) (hu : Integrable (synth g))
    (hg2 : Integrable fun ξ => ‖g ξ‖ * |dualPhase lam ξ|)
    (hbig : (∫ ξ, ‖g ξ‖ * |dualPhase lam ξ|) < a * ‖synth g 0‖) :
    oscInt lam a (synth g) ≠ 0 := by
  rw [oscInt_synth hlam ha.ne' hg hu]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    fresnelFactor_ne_zero (mul_ne_zero ha.ne' (hlam i))) ?_
  intro hJ
  have h := norm_dualTerm_sub_le ha hg hg2
  rw [hJ, zero_sub, norm_neg, ← synth_zero, le_div_iff₀ ha] at h
  linarith

end Asymptotic

section Polar

variable {ι : Type*} [Fintype ι]

def sgn (l : ℝ) : ℝ := if 0 < l then 1 else -1

theorem I_cpow_half : I ^ (1 / 2 : ℂ) = cexp (I * ((Real.pi / 4 : ℝ) : ℂ)) := by
  rw [cpow_def_of_ne_zero I_ne_zero, log_I]
  congr 1
  push_cast
  ring

theorem negI_cpow_half : (-I) ^ (1 / 2 : ℂ) = cexp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) := by
  rw [cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I]
  congr 1
  push_cast
  ring

theorem fresnelFactor_one_polar {l : ℝ} (hl : l ≠ 0) :
    fresnelFactor 1 l =
      ((√(2 * Real.pi / |l|) : ℝ) : ℂ) * cexp (I * ((Real.pi / 4 * sgn l : ℝ) : ℂ)) := by
  unfold fresnelFactor
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl
  rcases hl.lt_or_gt with hneg | hpos
  · have h : 2 * (Real.pi : ℂ) * I / ((1 * l : ℝ) : ℂ) = ((2 * Real.pi / |l| : ℝ) : ℂ) * (-I) := by
      rw [abs_of_neg hneg]
      push_cast
      field_simp
    have hs : sgn l = -1 := by simp [sgn, not_lt.mpr hneg.le]
    rw [h, ofReal_mul_cpow (by positivity), ofReal_cpow_half (by positivity), negI_cpow_half, hs]
    congr 2
    push_cast
    ring
  · have h : 2 * (Real.pi : ℂ) * I / ((1 * l : ℝ) : ℂ) = ((2 * Real.pi / |l| : ℝ) : ℂ) * I := by
      rw [abs_of_pos hpos]
      push_cast
      field_simp
    have hs : sgn l = 1 := by simp [sgn, hpos]
    rw [h, ofReal_mul_cpow (by positivity), ofReal_cpow_half (by positivity), I_cpow_half, hs]
    congr 2
    push_cast
    ring

theorem fresnelConst_polar {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    fresnelConst lam = ((∏ i, √(2 * Real.pi / |lam i|) : ℝ) : ℂ) *
      cexp (I * ((Real.pi / 4 * ∑ i, sgn (lam i) : ℝ) : ℂ)) := by
  unfold fresnelConst
  simp_rw [fresnelFactor_one_polar (hlam _)]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
  push_cast
  congr 2
  rw [Finset.mul_sum, Finset.mul_sum]

theorem norm_fresnelConst {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    ‖fresnelConst lam‖ = ∏ i, √(2 * Real.pi / |lam i|) := by
  rw [fresnelConst_polar hlam, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _),
    show I * ((Real.pi / 4 * ∑ i, sgn (lam i) : ℝ) : ℂ) =
      ((Real.pi / 4 * ∑ i, sgn (lam i) : ℝ) : ℂ) * I by ring, norm_exp_ofReal_mul_I, mul_one]

end Polar

section MorseBott

variable {ι : Type*} [Fintype ι] {T : Type*} [MeasurableSpace T] (ν : Measure T) [SFinite ν]

def synthMB (G : (ι → ℝ) × T → ℂ) (z : (ι → ℝ) × T) : ℂ :=
  ∫ ξ, G (ξ, z.2) * cexp (I * (pairing ξ z.1 : ℂ))

def oscIntMB (lam : ι → ℝ) (a : ℝ) (w : (ι → ℝ) × T → ℂ) : ℂ :=
  ∫ z, cexp (I * ((a / 2 * quadForm lam z.1 : ℝ) : ℂ)) * w z ∂((volume : Measure (ι → ℝ)).prod ν)

omit [MeasurableSpace T] in
theorem synthMB_zero (G : (ι → ℝ) × T → ℂ) (t : T) : synthMB G (0, t) = ∫ ξ, G (ξ, t) := by
  simp [synthMB, pairing]

theorem integral_synthMB_zero {G : (ι → ℝ) × T → ℂ}
    (hG : Integrable G ((volume : Measure (ι → ℝ)).prod ν)) :
    ∫ t, synthMB G (0, t) ∂ν = ∫ z, G z ∂((volume : Measure (ι → ℝ)).prod ν) := by
  simp_rw [synthMB_zero]
  exact (integral_prod_symm G hG).symm

theorem measurable_dualPhase_fst (lam : ι → ℝ) :
    Measurable fun z : (ι → ℝ) × T => dualPhase lam z.1 :=
  (measurable_dualPhase lam).comp measurable_fst

theorem oscIntMB_synth {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {a : ℝ} (ha : a ≠ 0)
    {G : (ι → ℝ) × T → ℂ} (hG : Integrable G ((volume : Measure (ι → ℝ)).prod ν))
    (hw : Integrable (synthMB G) ((volume : Measure (ι → ℝ)).prod ν)) :
    oscIntMB ν lam a (synthMB G) = (∏ i, fresnelFactor a (lam i)) *
      ∫ z, G z * cexp (-(I * ((dualPhase lam z.1 / a : ℝ) : ℂ))) ∂((volume : Measure (ι → ℝ)).prod ν) := by
  have hc : Measurable fun z : (ι → ℝ) × T => cexp (I * ((a / 2 * quadForm lam z.1 : ℝ) : ℂ)) := by
    have h0 : Continuous fun x : ι → ℝ => cexp (I * ((a / 2 * quadForm lam x : ℝ) : ℂ)) := by
      unfold quadForm; fun_prop
    exact h0.measurable.comp measurable_fst
  have hint1 : Integrable (fun z => cexp (I * ((a / 2 * quadForm lam z.1 : ℝ) : ℂ)) * synthMB G z)
      ((volume : Measure (ι → ℝ)).prod ν) :=
    hw.bdd_mul (c := 1) hc.aestronglyMeasurable (ae_of_all _ fun z => by
      rw [show I * ((a / 2 * quadForm lam z.1 : ℝ) : ℂ) = ((a / 2 * quadForm lam z.1 : ℝ) : ℂ) * I
        by ring, norm_exp_ofReal_mul_I])
  have hint2 := integrable_mul_phase hG (measurable_dualPhase_fst (T := T) lam) a
  unfold oscIntMB
  rw [integral_prod_symm _ hint1, integral_prod_symm _ hint2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hG.prod_left_ae, hw.prod_left_ae] with t hGt hwt
  exact oscInt_synth hlam ha hGt hwt

theorem oscIntMB_scaled_eq {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {a : ℝ} (ha : 0 < a)
    {G : (ι → ℝ) × T → ℂ} (hG : Integrable G ((volume : Measure (ι → ℝ)).prod ν))
    (hw : Integrable (synthMB G) ((volume : Measure (ι → ℝ)).prod ν)) :
    ((√a : ℝ) : ℂ) ^ Fintype.card ι * oscIntMB ν lam a (synthMB G) = fresnelConst lam *
      ∫ z, G z * cexp (-(I * ((dualPhase lam z.1 / a : ℝ) : ℂ))) ∂((volume : Measure (ι → ℝ)).prod ν) := by
  rw [oscIntMB_synth ν hlam ha.ne' hG hw, ← mul_assoc, scale_prod_fresnelFactor ha]

theorem tendsto_oscIntMB {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {G : (ι → ℝ) × T → ℂ}
    (hG : Integrable G ((volume : Measure (ι → ℝ)).prod ν))
    (hw : Integrable (synthMB G) ((volume : Measure (ι → ℝ)).prod ν)) :
    Tendsto (fun a : ℝ => ((√a : ℝ) : ℂ) ^ Fintype.card ι * oscIntMB ν lam a (synthMB G)) atTop
      (𝓝 (fresnelConst lam * ∫ t, synthMB G (0, t) ∂ν)) := by
  rw [integral_synthMB_zero ν hG]
  refine ((tendsto_phaseInt hG (measurable_dualPhase_fst (T := T) lam)).const_mul _).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact (oscIntMB_scaled_eq ν hlam ha hG hw).symm

theorem oscIntMB_remainder {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {a : ℝ} (ha : 0 < a)
    {G : (ι → ℝ) × T → ℂ} (hG : Integrable G ((volume : Measure (ι → ℝ)).prod ν))
    (hw : Integrable (synthMB G) ((volume : Measure (ι → ℝ)).prod ν))
    (hG2 : Integrable (fun z => ‖G z‖ * |dualPhase lam z.1|) ((volume : Measure (ι → ℝ)).prod ν)) :
    ‖((√a : ℝ) : ℂ) ^ Fintype.card ι * oscIntMB ν lam a (synthMB G) -
        fresnelConst lam * ∫ t, synthMB G (0, t) ∂ν‖ ≤
      ‖fresnelConst lam‖ *
        ((∫ z, ‖G z‖ * |dualPhase lam z.1| ∂((volume : Measure (ι → ℝ)).prod ν)) / a) := by
  rw [oscIntMB_scaled_eq ν hlam ha hG hw, integral_synthMB_zero ν hG, ← mul_sub, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (norm_phaseInt_sub_le hG (measurable_dualPhase_fst (T := T) lam) hG2 ha) (norm_nonneg _)

theorem oscIntMB_ne_zero {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) {a : ℝ} (ha : 0 < a)
    {G : (ι → ℝ) × T → ℂ} (hG : Integrable G ((volume : Measure (ι → ℝ)).prod ν))
    (hw : Integrable (synthMB G) ((volume : Measure (ι → ℝ)).prod ν))
    (hG2 : Integrable (fun z => ‖G z‖ * |dualPhase lam z.1|) ((volume : Measure (ι → ℝ)).prod ν))
    (hbig : (∫ z, ‖G z‖ * |dualPhase lam z.1| ∂((volume : Measure (ι → ℝ)).prod ν)) <
      a * ‖∫ t, synthMB G (0, t) ∂ν‖) :
    oscIntMB ν lam a (synthMB G) ≠ 0 := by
  rw [oscIntMB_synth ν hlam ha.ne' hG hw]
  refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
    fresnelFactor_ne_zero (mul_ne_zero ha.ne' (hlam i))) ?_
  intro hJ
  have h := norm_phaseInt_sub_le hG (measurable_dualPhase_fst (T := T) lam) hG2 ha
  rw [hJ, zero_sub, norm_neg, ← integral_synthMB_zero ν hG, le_div_iff₀ ha] at h
  linarith

theorem tendsto_ratio_oscIntMB {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0)
    {G G₁ : (ι → ℝ) × T → ℂ}
    (hG : Integrable G ((volume : Measure (ι → ℝ)).prod ν))
    (hw : Integrable (synthMB G) ((volume : Measure (ι → ℝ)).prod ν))
    (hG₁ : Integrable G₁ ((volume : Measure (ι → ℝ)).prod ν))
    (hw₁ : Integrable (synthMB G₁) ((volume : Measure (ι → ℝ)).prod ν))
    (hden : ∫ t, synthMB G₁ (0, t) ∂ν ≠ 0) :
    Tendsto (fun a : ℝ => oscIntMB ν lam a (synthMB G) / oscIntMB ν lam a (synthMB G₁)) atTop
      (𝓝 ((∫ t, synthMB G (0, t) ∂ν) / ∫ t, synthMB G₁ (0, t) ∂ν)) := by
  have hC := fresnelConst_ne_zero hlam
  have h := (tendsto_oscIntMB ν hlam hG hw).div (tendsto_oscIntMB ν hlam hG₁ hw₁)
    (mul_ne_zero hC hden)
  rw [mul_div_mul_left _ _ hC] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have hs : ((√a : ℝ) : ℂ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.mpr ha).ne')
  exact mul_div_mul_left _ _ hs

end MorseBott

section Gaussian

variable {ι : Type*} [Fintype ι]

def gaussG (ξ : ι → ℝ) : ℂ := cexp (-∑ i, (1 : ℂ) * (ξ i : ℂ) ^ 2)

theorem integrable_gaussG : Integrable (gaussG (ι := ι)) := by
  have h := GaussianFourier.integrable_cexp_neg_sum_mul_add (ι := ι) (b := fun _ => (1 : ℂ))
    (fun _ => by simp) (fun _ => 0)
  unfold gaussG
  simpa using h

theorem synth_gaussG (x : ι → ℝ) :
    synth gaussG x = ∏ i, (Real.pi : ℂ) ^ (1 / 2 : ℂ) * cexp (-(1 / 4 : ℂ) * (x i : ℂ) ^ 2) := by
  unfold synth gaussG
  have hpt : ∀ ξ : ι → ℝ, cexp (-∑ i, (1 : ℂ) * (ξ i : ℂ) ^ 2) * cexp (I * (pairing ξ x : ℂ)) =
      cexp (-∑ i, (fun _ => (1 : ℂ)) i * (ξ i : ℂ) ^ 2 + ∑ i, (I * (x i : ℂ)) * ξ i) := by
    intro ξ
    rw [← Complex.exp_add]
    congr 1
    unfold pairing
    push_cast
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hpt]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add (fun _ => by simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [div_one]
  congr 2
  ring_nf
  rw [I_sq]
  ring

theorem integrable_synth_gaussG : Integrable (synth (gaussG (ι := ι))) := by
  have h1 : Integrable fun t : ℝ => (Real.pi : ℂ) ^ (1 / 2 : ℂ) * cexp (-(1 / 4 : ℂ) * (t : ℂ) ^ 2) :=
    (integrable_cexp_neg_mul_sq (b := 1 / 4) (by norm_num)).const_mul _
  have h := Integrable.fintype_prod (ι := ι) (f := fun _ (t : ℝ) =>
    (Real.pi : ℂ) ^ (1 / 2 : ℂ) * cexp (-(1 / 4 : ℂ) * (t : ℂ) ^ 2))
    (μ := fun _ => (volume : Measure ℝ)) (fun _ => h1)
  rw [← volume_pi] at h
  exact h.congr (ae_of_all _ fun x => (synth_gaussG x).symm)

theorem synth_gaussG_zero : synth (gaussG (ι := ι)) 0 = ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ^ Fintype.card ι := by
  rw [synth_gaussG]
  simp

theorem synth_gaussG_zero_ne : synth (gaussG (ι := ι)) 0 ≠ 0 := by
  rw [synth_gaussG_zero]
  exact pow_ne_zero _ (cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero)))

theorem norm_gaussG (ξ : ι → ℝ) : ‖gaussG ξ‖ = ∏ i, Real.exp (-(ξ i ^ 2)) := by
  rw [gaussG, Complex.norm_exp, ← Real.exp_sum]
  congr 1
  have h : ∀ i, (1 : ℂ) * (ξ i : ℂ) ^ 2 = ((ξ i ^ 2 : ℝ) : ℂ) := by intro i; push_cast; ring
  simp only [h, neg_re, re_sum, ofReal_re, Finset.sum_neg_distrib]

theorem integrable_gaussG_moment (lam : ι → ℝ) :
    Integrable fun ξ : ι → ℝ => ‖gaussG ξ‖ * |dualPhase lam ξ| := by
  classical
  have h1 : ∀ j : ι, ∀ i : ι, Integrable fun t : ℝ => (if i = j then t ^ 2 else 1) * Real.exp (-(t ^ 2)) := by
    intro j i
    by_cases hij : i = j
    · simp only [hij, if_true]
      have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := 2) (by norm_num)
      refine this.congr (ae_of_all _ fun t => ?_)
      simp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring_nf
    · simp only [hij, if_false, one_mul]
      have := integrable_exp_neg_mul_sq (b := 1) one_pos
      refine this.congr (ae_of_all _ fun t => ?_)
      simp
  have hj : ∀ j : ι, Integrable fun ξ : ι → ℝ => ξ j ^ 2 * ∏ i, Real.exp (-(ξ i ^ 2)) := by
    intro j
    have h := Integrable.fintype_prod (ι := ι) (f := fun i t =>
      (if i = j then t ^ 2 else 1) * Real.exp (-(t ^ 2))) (μ := fun _ => (volume : Measure ℝ)) (h1 j)
    rw [← volume_pi] at h
    refine h.congr (ae_of_all _ fun ξ => ?_)
    simp only
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
  have hsum : Integrable fun ξ : ι → ℝ =>
      ∑ j, (1 / (2 * |lam j|)) * (ξ j ^ 2 * ∏ i, Real.exp (-(ξ i ^ 2))) :=
    integrable_finset_sum _ fun j _ => (hj j).const_mul _
  refine hsum.mono' ?_ (ae_of_all _ fun ξ => ?_)
  · have : Continuous fun ξ : ι → ℝ => ‖gaussG ξ‖ * |dualPhase lam ξ| := by
      unfold gaussG dualPhase; fun_prop
    exact this.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _)), norm_gaussG,
      mul_comm]
    unfold dualPhase
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_div, abs_mul, abs_two, abs_of_nonneg (sq_nonneg _)]
    have hp : 0 ≤ ∏ i, Real.exp (-(ξ i ^ 2)) := Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
    rcases eq_or_ne (lam j) 0 with h0 | h0
    · simp [h0]
    · have : 0 < 2 * |lam j| := by positivity
      rw [div_mul_eq_mul_div, one_div_mul_eq_div]

theorem gaussian_nonvacuous {lam : ι → ℝ} (hlam : ∀ i, lam i ≠ 0) :
    Integrable (gaussG (ι := ι)) ∧ Integrable (synth (gaussG (ι := ι))) ∧
      Integrable (fun ξ : ι → ℝ => ‖gaussG ξ‖ * |dualPhase lam ξ|) ∧
      synth (gaussG (ι := ι)) 0 ≠ 0 ∧
      Tendsto (fun a : ℝ => ((√a : ℝ) : ℂ) ^ Fintype.card ι * oscInt lam a (synth gaussG)) atTop
        (𝓝 (fresnelConst lam * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ^ Fintype.card ι)) ∧
      ∀ᶠ a in atTop, oscInt lam a (synth (gaussG (ι := ι))) ≠ 0 := by
  refine ⟨integrable_gaussG, integrable_synth_gaussG, integrable_gaussG_moment lam,
    synth_gaussG_zero_ne, ?_, ?_⟩
  · rw [← synth_gaussG_zero]
    exact tendsto_oscInt hlam integrable_gaussG integrable_synth_gaussG
  · set M := ∫ ξ, ‖gaussG ξ‖ * |dualPhase lam ξ|
    have hpos : 0 < ‖synth (gaussG (ι := ι)) 0‖ := norm_pos_iff.mpr synth_gaussG_zero_ne
    filter_upwards [eventually_gt_atTop (max 0 (M / ‖synth (gaussG (ι := ι)) 0‖))] with a ha
    have ha0 : 0 < a := lt_of_le_of_lt (le_max_left _ _) ha
    refine oscInt_ne_zero hlam ha0 integrable_gaussG integrable_synth_gaussG
      (integrable_gaussG_moment lam) ?_
    have := lt_of_le_of_lt (le_max_right _ _) ha
    rw [div_lt_iff₀ hpos] at this
    linarith

def gaussMB (z : (ι → ℝ) × ℝ) : ℂ := gaussG z.1 * cexp (-(1 : ℂ) * (z.2 : ℂ) ^ 2)

theorem integrable_gaussProfile : Integrable fun t : ℝ => cexp (-(1 : ℂ) * (t : ℂ) ^ 2) :=
  integrable_cexp_neg_mul_sq (by simp)

theorem synthMB_gaussMB (z : (ι → ℝ) × ℝ) :
    synthMB gaussMB z = synth gaussG z.1 * cexp (-(1 : ℂ) * (z.2 : ℂ) ^ 2) := by
  unfold synthMB synth gaussMB
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  simp only
  ring

theorem gaussianMB_nonvacuous (lam : ι → ℝ) :
    Integrable (gaussMB (ι := ι)) ((volume : Measure (ι → ℝ)).prod volume) ∧
      Integrable (synthMB (gaussMB (ι := ι))) ((volume : Measure (ι → ℝ)).prod volume) ∧
      Integrable (fun z => ‖gaussMB (ι := ι) z‖ * |dualPhase lam z.1|)
        ((volume : Measure (ι → ℝ)).prod volume) ∧
      ∫ t, synthMB (gaussMB (ι := ι)) (0, t) ≠ 0 := by
  refine ⟨integrable_gaussG.mul_prod integrable_gaussProfile, ?_, ?_, ?_⟩
  · refine (integrable_synth_gaussG.mul_prod integrable_gaussProfile).congr
      (ae_of_all _ fun z => (synthMB_gaussMB z).symm)
  · refine ((integrable_gaussG_moment lam).mul_prod integrable_gaussProfile.norm).congr
      (ae_of_all _ fun z => ?_)
    simp only [gaussMB, norm_mul]
    ring
  · simp_rw [synthMB_gaussMB]
    rw [integral_const_mul, integral_gaussian_complex (by simp)]
    refine mul_ne_zero synth_gaussG_zero_ne ?_
    exact cpow_ne_zero_iff.mpr (Or.inl (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) one_ne_zero))

end Gaussian

section Scope

variable {ι : Type*} [Fintype ι]

theorem continuous_synth {g : (ι → ℝ) → ℂ} (hg : Integrable g) : Continuous (synth g) := by
  have hc : ∀ ξ : ι → ℝ, Continuous fun x : ι → ℝ => cexp (I * (pairing ξ x : ℂ)) := by
    intro ξ; unfold pairing; fun_prop
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖) (fun x => ?_) (fun x => ?_)
    hg.norm (ae_of_all _ fun ξ => continuous_const.mul (hc ξ))
  · have : Continuous fun ξ : ι → ℝ => cexp (I * (pairing ξ x : ℂ)) := by unfold pairing; fun_prop
    exact hg.aestronglyMeasurable.mul this.aestronglyMeasurable
  · refine ae_of_all _ fun ξ => ?_
    rw [norm_mul, show I * (pairing ξ x : ℂ) = ((pairing ξ x : ℝ) : ℂ) * I by ring,
      norm_exp_ofReal_mul_I, mul_one]

theorem not_eq_synth_of_not_continuous {u : (ι → ℝ) → ℂ} (hu : ¬ Continuous u)
    {g : (ι → ℝ) → ℂ} (hg : Integrable g) : u ≠ synth g := by
  rintro rfl
  exact hu (continuous_synth hg)

end Scope

end

end Title1StationaryPhaseFresnel
end SevenGaps
end Gravity
end RecognitionPhysics
