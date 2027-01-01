import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
namespace RecognitionPhysics.Thermodynamics.NativeChargeSpectralGoldenRule

open Filter MeasureTheory
open scoped Topology

def observationWindow (T t : ℝ) : ℝ := max (1 - |t| / T) 0

theorem observationWindow_nonneg (T t : ℝ) : 0 ≤ observationWindow T t :=
  le_max_right _ _

theorem observationWindow_le_one {T : ℝ} (hT : 0 < T) (t : ℝ) :
    observationWindow T t ≤ 1 := by
  apply max_le
  · have h := div_nonneg (abs_nonneg t) hT.le
    linarith
  · norm_num

theorem observationWindow_continuous (T : ℝ) : Continuous (observationWindow T) := by
  unfold observationWindow
  fun_prop

theorem observationWindow_tendsto (t : ℝ) :
    Tendsto (fun T : ℝ => observationWindow T t) atTop (𝓝 1) := by
  have h : Tendsto (fun T : ℝ => |t| / T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.const_mul |t|)
  simpa only [observationWindow, sub_zero, max_eq_left (by norm_num : (0 : ℝ) ≤ 1)] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub h).max (tendsto_const_nhds (x := (0 : ℝ)))

def windowedCorrelation (C : ℝ → ℂ) (T : ℝ) : ℂ :=
  ∫ t : ℝ, (observationWindow T t : ℂ) * C t

theorem windowedCorrelation_tendsto (C : ℝ → ℂ) (hC : Integrable C) :
    Tendsto (windowedCorrelation C) atTop (𝓝 (∫ t : ℝ, C t)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖C t‖)
  · exact Filter.Eventually.of_forall (fun T =>
      ((Complex.continuous_ofReal.comp (observationWindow_continuous T)).aestronglyMeasurable.mul
        hC.aestronglyMeasurable))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    apply Filter.Eventually.of_forall
    intro t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (observationWindow_nonneg T t)]
    exact mul_le_of_le_one_left (norm_nonneg _) (observationWindow_le_one hT t)
  · exact hC.norm
  · apply Filter.Eventually.of_forall
    intro t
    simpa only [Complex.ofReal_one, one_mul] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (observationWindow_tendsto t)).mul_const (C t)

def frequencyCorrelation (C : ℝ → ℂ) (omega t : ℝ) : ℂ :=
  Complex.exp (Complex.I * omega * t) * C t

theorem frequencyCorrelation_norm (C : ℝ → ℂ) (omega t : ℝ) :
    ‖frequencyCorrelation C omega t‖ = ‖C t‖ := by
  rw [frequencyCorrelation, norm_mul, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem frequencyCorrelation_integrable (C : ℝ → ℂ) (hC : Integrable C) (omega : ℝ) :
    Integrable (frequencyCorrelation C omega) := by
  apply hC.norm.mono'
  · exact ((show Continuous (fun t : ℝ => Complex.exp (Complex.I * omega * t)) by
      fun_prop).aestronglyMeasurable.mul hC.aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun t => (frequencyCorrelation_norm C omega t).le)

def spectralTransform (C : ℝ → ℂ) (omega : ℝ) : ℂ :=
  ∫ t : ℝ, frequencyCorrelation C omega t

def finiteTimeCoefficient (C : ℝ → ℂ) (omega T : ℝ) : ℂ :=
  (T : ℂ) * windowedCorrelation (frequencyCorrelation C omega) T

theorem finiteTimeCoefficient_per_time (C : ℝ → ℂ) (omega : ℝ) {T : ℝ} (hT : T ≠ 0) :
    finiteTimeCoefficient C omega T / T = windowedCorrelation (frequencyCorrelation C omega) T := by
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  simp only [finiteTimeCoefficient]
  field_simp

theorem finiteTimeCoefficient_rate_limit (C : ℝ → ℂ) (hC : Integrable C) (omega : ℝ) :
    Tendsto (fun T : ℝ => finiteTimeCoefficient C omega T / T) atTop
      (𝓝 (spectralTransform C omega)) := by
  apply (windowedCorrelation_tendsto _ (frequencyCorrelation_integrable C hC omega)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (finiteTimeCoefficient_per_time C omega hT.ne').symm

end RecognitionPhysics.Thermodynamics.NativeChargeSpectralGoldenRule
