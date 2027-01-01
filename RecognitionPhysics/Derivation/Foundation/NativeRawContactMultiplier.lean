import RecognitionPhysics.Derivation.Cost.RawContactDerivative
import Mathlib.MeasureTheory.Function.L2Space

namespace RecognitionPhysics.Derivation.Foundation.NativeRawContactMultiplier

open MeasureTheory
open RecognitionPhysics.Cost.RawContactTail
open scoped ENNReal InnerProductSpace

noncomputable section

theorem rawX_kernel_formula (s : ℝ) :
    rawX s = Real.sqrt (1 + (s / 2) ^ 2) + s / 2 := by
  have hroot : Real.sqrt (1 + (s / 2) ^ 2) = Real.sqrt (s ^ 2 + 4) / 2 := by
    rw [show 1 + (s / 2) ^ 2 = (s ^ 2 + 4) / 4 by ring,
      Real.sqrt_div (by positivity)]
    norm_num
  rw [hroot, rawX]
  ring

theorem rawF_kernel_formula (s : ℝ) :
    rawF s =
      ((Real.sqrt (1 + (s / 2) ^ 2) + s / 2) +
        (Real.sqrt (1 + ((s + 1) / 2) ^ 2) + (s + 1) / 2)) / 2 := by
  simp only [rawF, rawX_kernel_formula]

theorem rawF_lipschitz : LipschitzWith 1 rawF := by
  apply lipschitzWith_of_nnnorm_deriv_le
    (fun x => (hasDerivAt_rawF x).differentiableAt)
  intro x
  rw [(hasDerivAt_rawF x).deriv]
  change |rawFSlope x| ≤ (1 : ℝ)
  rw [abs_of_nonneg (rawFSlope_nonneg x)]
  exact rawFSlope_le_one x

theorem rawF_shift_bound (ell y : ℝ) :
    rawF (ell + y) ≤ |y| + rawF ell := by
  have h := rawF_lipschitz.dist_le_mul (ell + y) ell
  simp only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left] at h
  linarith [le_abs_self (rawF (ell + y) - rawF ell)]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def coordinateDomain (q : α → ℝ) : Submodule ℂ (Lp ℂ 2 μ) where
  carrier := {ψ | MemLp (fun a => (q a : ℂ) * ψ a) 2 μ}
  zero_mem' := by
    refine MemLp.ae_eq ?_ (MemLp.zero : MemLp (0 : α → ℂ) 2 μ)
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with a ha
    change (0 : ℂ) = (q a : ℂ) * (0 : Lp ℂ 2 μ) a
    rw [ha]
    simp
  add_mem' := by
    intro ψ φ hψ hφ
    refine MemLp.ae_eq ?_ (hψ.add hφ)
    filter_upwards [Lp.coeFn_add ψ φ] with a ha
    change (q a : ℂ) * ψ a + (q a : ℂ) * φ a = (q a : ℂ) * (ψ + φ) a
    rw [ha]
    simp only [Pi.add_apply, mul_add]
  smul_mem' := by
    intro c ψ hψ
    refine MemLp.ae_eq ?_ (hψ.const_mul c)
    filter_upwards [Lp.coeFn_smul c ψ] with a ha
    simp only [ha, Pi.smul_apply, smul_eq_mul]
    ring

def coordinateValue (q : α → ℝ) (ψ : coordinateDomain (μ := μ) q) : Lp ℂ 2 μ :=
  ψ.property.toLp (fun a => (q a : ℂ) * (ψ : Lp ℂ 2 μ) a)

theorem coordinateValue_ae (q : α → ℝ) (ψ : coordinateDomain (μ := μ) q) :
    coordinateValue q ψ =ᵐ[μ] fun a => (q a : ℂ) * (ψ : Lp ℂ 2 μ) a :=
  ψ.property.coeFn_toLp

theorem raw_memLp {q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (ell : ℝ) (ψ : coordinateDomain (μ := μ) q) :
    MemLp (fun a => (rawF (ell + q a) : ℂ) * (ψ : Lp ℂ 2 μ) a) 2 μ := by
  have hm : AEStronglyMeasurable (fun a => rawF (ell + q a)) μ :=
    rawF_lipschitz.continuous.comp_aestronglyMeasurable (hq.const_add ell)
  apply (ψ.property.norm.add ((Lp.memLp (ψ : Lp ℂ 2 μ)).norm.const_mul (rawF ell))).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul
      (Lp.aestronglyMeasurable _))
  exact Filter.Eventually.of_forall fun a => by
    simp only [Pi.add_apply, Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (rawF_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right (rawF_shift_bound ell (q a))
      (norm_nonneg ((ψ : Lp ℂ 2 μ) a))]

def rawValue {q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (ell : ℝ) (ψ : coordinateDomain (μ := μ) q) : Lp ℂ 2 μ :=
  (raw_memLp hq ell ψ).toLp _

theorem rawValue_ae {q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (ell : ℝ) (ψ : coordinateDomain (μ := μ) q) :
    rawValue hq ell ψ =ᵐ[μ]
      fun a => (rawF (ell + q a) : ℂ) * (ψ : Lp ℂ 2 μ) a :=
  (raw_memLp hq ell ψ).coeFn_toLp

def rawOperator {q : α → ℝ} (hq : AEStronglyMeasurable q μ) (ell : ℝ) :
    coordinateDomain (μ := μ) q →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := rawValue hq ell
  map_add' ψ φ := by
    apply Lp.ext
    filter_upwards [rawValue_ae hq ell (ψ + φ), rawValue_ae hq ell ψ,
      rawValue_ae hq ell φ, Lp.coeFn_add (ψ : Lp ℂ 2 μ) (φ : Lp ℂ 2 μ),
      Lp.coeFn_add (rawValue hq ell ψ) (rawValue hq ell φ)] with a h1 h2 h3 h4 h5
    simp only [h1, h2, h3, h4, h5, Submodule.coe_add, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    apply Lp.ext
    filter_upwards [rawValue_ae hq ell (c • ψ), rawValue_ae hq ell ψ,
      Lp.coeFn_smul c (ψ : Lp ℂ 2 μ), Lp.coeFn_smul c (rawValue hq ell ψ)]
      with a h1 h2 h3 h4
    simp only [h1, h2, h3, h4, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    ring

theorem rawOperator_symmetric {q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (ell : ℝ) (ψ φ : coordinateDomain (μ := μ) q) :
    inner ℂ (rawOperator hq ell ψ) (φ : Lp ℂ 2 μ) =
      inner ℂ (ψ : Lp ℂ 2 μ) (rawOperator hq ell φ) := by
  simp only [rawOperator, LinearMap.coe_mk, AddHom.coe_mk, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rawValue_ae hq ell ψ, rawValue_ae hq ell φ] with a hψ hφ
  rw [hψ, hφ]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

theorem rawOperator_nonneg {q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (ell : ℝ) (ψ : coordinateDomain (μ := μ) q) :
    0 ≤ (inner ℂ (ψ : Lp ℂ 2 μ) (rawOperator hq ell ψ)).re := by
  change 0 ≤ (inner ℂ (ψ : Lp ℂ 2 μ) (rawValue hq ell ψ)).re
  rw [L2.inner_def]
  have hre := integral_re
    (L2.integrable_inner (𝕜 := ℂ) (ψ : Lp ℂ 2 μ) (rawValue hq ell ψ))
  simp only [RCLike.re_eq_complex_re] at hre
  rw [← hre]
  apply integral_nonneg_of_ae
  filter_upwards [rawValue_ae hq ell ψ] with a ha
  rw [ha]
  change 0 ≤ (inner ℂ ((ψ : Lp ℂ 2 μ) a)
    ((rawF (ell + q a) : ℂ) • (ψ : Lp ℂ 2 μ) a)).re
  rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  apply mul_nonneg (rawF_nonneg _)
  simpa only [RCLike.re_eq_complex_re] using
    (inner_self_nonneg (𝕜 := ℂ) (x := (ψ : Lp ℂ 2 μ) a))

theorem centered_raw_norm_le {q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (ell : ℝ) (ψ : coordinateDomain (μ := μ) q) :
    ‖rawValue hq ell ψ - (rawF ell : ℂ) • (ψ : Lp ℂ 2 μ)‖ ≤
      ‖coordinateValue q ψ‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [rawValue_ae hq ell ψ, coordinateValue_ae q ψ,
    Lp.coeFn_sub (rawValue hq ell ψ) ((rawF ell : ℂ) • (ψ : Lp ℂ 2 μ)),
    Lp.coeFn_smul (rawF ell : ℂ) (ψ : Lp ℂ 2 μ)] with a h1 h2 h3 h4
  simp only [h3, Pi.sub_apply, h1, h4, h2, Pi.smul_apply,
    smul_eq_mul, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h := rawF_lipschitz.dist_le_mul (ell + q a) ell
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_cancel_left] using h

theorem raw_norm_le {q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (ell : ℝ) (ψ : coordinateDomain (μ := μ) q) :
    ‖rawValue hq ell ψ‖ ≤ ‖coordinateValue q ψ‖ +
      rawF ell * ‖(ψ : Lp ℂ 2 μ)‖ := by
  have h := norm_add_le
    (rawValue hq ell ψ - (rawF ell : ℂ) • (ψ : Lp ℂ 2 μ))
    ((rawF ell : ℂ) • (ψ : Lp ℂ 2 μ))
  rw [sub_add_cancel, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (rawF_nonneg _)] at h
  linarith [centered_raw_norm_le hq ell ψ]

theorem raw_load_change_norm_le {q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (ell ell' : ℝ) (ψ : coordinateDomain (μ := μ) q) :
    ‖rawValue hq ell ψ - rawValue hq ell' ψ‖ ≤
      |ell - ell'| * ‖(ψ : Lp ℂ 2 μ)‖ := by
  have h : ‖rawValue hq ell ψ - rawValue hq ell' ψ‖ ≤
      ‖((|ell - ell'| : ℝ) : ℂ) • (ψ : Lp ℂ 2 μ)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [rawValue_ae hq ell ψ, rawValue_ae hq ell' ψ,
      Lp.coeFn_sub (rawValue hq ell ψ) (rawValue hq ell' ψ),
      Lp.coeFn_smul ((|ell - ell'| : ℝ) : ℂ) (ψ : Lp ℂ 2 μ)] with a h1 h2 h3 h4
    simp only [h3, Pi.sub_apply, h1, h2, h4, Pi.smul_apply,
      smul_eq_mul, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hb := rawF_lipschitz.dist_le_mul (ell + q a) (ell' + q a)
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_right_eq_sub] using hb
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_abs] using h

theorem raw_relative_bound {q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (ell : ℝ) (ψ : coordinateDomain (μ := μ) q) (energy : Lp ℂ 2 μ)
    {epsilon c : ℝ}
    (hcoordinate : ‖coordinateValue q ψ‖ ≤
      epsilon * ‖energy‖ + c * ‖(ψ : Lp ℂ 2 μ)‖) :
    ‖rawValue hq ell ψ‖ ≤
      epsilon * ‖energy‖ + (c + rawF ell) * ‖(ψ : Lp ℂ 2 μ)‖ := by
  have h := raw_norm_le hq ell ψ
  nlinarith

def CoordinateRealizationExists
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : Submodule ℂ E) (field : D →ₗ[ℂ] E) : Prop :=
  ∃ (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 μ) (q : α → ℝ),
    AEStronglyMeasurable q μ ∧
      ∀ ψ : D, (U (field ψ) : α → ℂ) =ᵐ[μ]
        fun a => (q a : ℂ) * U (ψ : E) a

end
end RecognitionPhysics.Derivation.Foundation.NativeRawContactMultiplier
