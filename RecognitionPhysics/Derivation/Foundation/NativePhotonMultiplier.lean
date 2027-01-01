import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Mul

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonMultiplier

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {α H : Type*} [MeasurableSpace α]
variable {μ : Measure α}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def complexWeight (w : Lp ℝ ∞ μ) : Lp ℂ ∞ μ :=
  Complex.ofRealCLM.compLp w

theorem complexWeight_ae (w : Lp ℝ ∞ μ) :
    complexWeight w =ᵐ[μ] fun x => (w x : ℂ) := by
  simpa only [complexWeight, Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.coeFn_compLp w

theorem complexWeight_norm_le (w : Lp ℝ ∞ μ) :
    ‖complexWeight w‖ ≤ ‖w‖ := by
  have hcast : ‖Complex.ofRealCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro r
    simp
  calc
    ‖complexWeight w‖ ≤ ‖Complex.ofRealCLM‖ * ‖w‖ :=
      Complex.ofRealCLM.norm_compLp_le w
    _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hcast (norm_nonneg w)
    _ = ‖w‖ := one_mul _

def multiplier (w : Lp ℝ ∞ μ) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  ((ContinuousLinearMap.lsmul ℂ ℂ :
      ℂ →L[ℂ] H →L[ℂ] H).holderL μ ∞ 2 2) (complexWeight w)

theorem multiplier_ae (w : Lp ℝ ∞ μ) (f : Lp H 2 μ) :
    multiplier w f =ᵐ[μ] fun x => (w x : ℂ) • f x := by
  change
    (ContinuousLinearMap.lsmul ℂ ℂ :
      ℂ →L[ℂ] H →L[ℂ] H).holder 2 (complexWeight w) f
      =ᵐ[μ] fun x => (w x : ℂ) • f x
  filter_upwards
    [(ContinuousLinearMap.lsmul ℂ ℂ :
        ℂ →L[ℂ] H →L[ℂ] H).coeFn_holder
          (r := 2) (complexWeight w) f,
      complexWeight_ae w] with x hx hw
  simpa only [ContinuousLinearMap.lsmul_apply, hw] using hx

theorem multiplier_norm_le (w : Lp ℝ ∞ μ) (f : Lp H 2 μ) :
    ‖multiplier w f‖ ≤ ‖w‖ * ‖f‖ := by
  let B : ℂ →L[ℂ] H →L[ℂ] H := ContinuousLinearMap.lsmul ℂ ℂ
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  change ‖B.holder 2 (complexWeight w) f‖ ≤ ‖w‖ * ‖f‖
  calc
    ‖B.holder 2 (complexWeight w) f‖
        ≤ ‖B‖ * ‖complexWeight w‖ * ‖f‖ :=
      B.norm_holder_apply_apply_le (complexWeight w) f
    _ ≤ 1 * ‖complexWeight w‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB (norm_nonneg (complexWeight w)))
        (norm_nonneg f)
    _ = ‖complexWeight w‖ * ‖f‖ := by rw [one_mul]
    _ ≤ ‖w‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_right (complexWeight_norm_le w) (norm_nonneg f)

theorem multiplier_opNorm_le (w : Lp ℝ ∞ μ) :
    ‖multiplier (H := H) w‖ ≤ ‖w‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w) (multiplier_norm_le w)

theorem multiplier_inner (w : Lp ℝ ∞ μ) (f g : Lp H 2 μ) :
    inner ℂ f (multiplier w g) =
      ∫ x, (w x : ℂ) * inner ℂ (f x) (g x) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae w g] with x hx
  rw [hx, inner_smul_right]

theorem multiplier_isSelfAdjoint (w : Lp ℝ ∞ μ) :
    IsSelfAdjoint (multiplier (H := H) w) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (multiplier w f) g = inner ℂ f (multiplier w g)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae w f, multiplier_ae w g] with x hf hg
  rw [hf, hg]
  simp only [inner_smul_left, inner_smul_right]
  simp

theorem multiplier_nonneg (w : Lp ℝ ∞ μ)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (f : Lp H 2 μ) :
    0 ≤ Complex.re (inner ℂ f (multiplier w f)) := by
  change 0 ≤ RCLike.re (inner ℂ f (multiplier w f))
  rw [L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) f (multiplier w f))]
  apply integral_nonneg_of_ae
  filter_upwards [multiplier_ae w f, hw] with x hx hnonneg
  rw [hx, inner_smul_right]
  change 0 ≤ Complex.re ((w x : ℂ) * inner ℂ (f x) (f x))
  simpa only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] using
      mul_nonneg hnonneg (inner_self_nonneg (𝕜 := ℂ) (x := f x))

def multiplierOfMemLp (w : α → ℝ) (hw : MemLp w ∞ μ) :
    Lp H 2 μ →L[ℂ] Lp H 2 μ := multiplier (hw.toLp w)

theorem multiplierOfMemLp_ae (w : α → ℝ)
    (hw : MemLp w ∞ μ) (f : Lp H 2 μ) :
    multiplierOfMemLp w hw f =ᵐ[μ] fun x => (w x : ℂ) • f x := by
  filter_upwards [multiplier_ae (hw.toLp w) f, hw.coeFn_toLp] with x hx hwx
  change (multiplier (hw.toLp w) f) x = _
  simpa only [hwx] using hx

theorem multiplierOfMemLp_isSelfAdjoint (w : α → ℝ) (hw : MemLp w ∞ μ) :
    IsSelfAdjoint (multiplierOfMemLp (H := H) w hw) :=
  multiplier_isSelfAdjoint (hw.toLp w)

theorem multiplierOfMemLp_nonneg (w : α → ℝ)
    (hw : MemLp w ∞ μ) (hpos : ∀ᵐ x ∂μ, 0 ≤ w x) (f : Lp H 2 μ) :
    0 ≤ Complex.re (inner ℂ f (multiplierOfMemLp w hw f)) := by
  apply multiplier_nonneg (hw.toLp w) ?_ f
  filter_upwards [hw.coeFn_toLp, hpos] with x hx hp
  simpa only [hx] using hp

def boundedWeight (w : α → ℝ) (hw : Measurable w)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) : Lp ℝ ∞ μ :=
  (memLp_top_of_bound hw.aestronglyMeasurable C hC).toLp w

theorem boundedWeight_ae (w : α → ℝ) (hw : Measurable w)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖w x‖ ≤ C) :
    boundedWeight w hw C hC =ᵐ[μ] w :=
  (memLp_top_of_bound hw.aestronglyMeasurable C hC).coeFn_toLp

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonMultiplier
