import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

namespace RecognitionPhysics.Derivation.Foundation.WilsonTiltedReferenceLaw

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def referenceTilt (μ : Measure Ω) (w : Ω → ℝ) : Measure Ω :=
  μ.withDensity (fun x => ENNReal.ofReal (w x / ∫ y, w y ∂μ))

theorem normalizing_constant_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w theta : Ω → ℝ) (hw : Integrable w μ) (htheta : Integrable theta μ)
    (hwlo : ∀ x, (1 : ℝ) ≤ w x) (hwtheta : ∀ x, w x ≤ theta x)
    (htheta9 : (∫ x, theta x ∂μ) ≤ 9) :
    (1 : ℝ) ≤ ∫ x, w x ∂μ ∧ (∫ x, w x ∂μ) ≤ 9 := by
  have hlo : (∫ x, (1 : ℝ) ∂μ) ≤ ∫ x, w x ∂μ := by
    exact integral_mono (integrable_const (1 : ℝ)) hw (fun x => hwlo x)
  have hhi : (∫ x, w x ∂μ) ≤ ∫ x, theta x ∂μ := by
    exact integral_mono hw htheta (fun x => hwtheta x)
  have hconst : (∫ x, (1 : ℝ) ∂μ) = 1 := by
    simp [integral_const]
  rw [hconst] at hlo
  exact ⟨hlo, hhi.trans htheta9⟩

theorem referenceTilt_isProbabilityMeasure (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w theta : Ω → ℝ) (hw : Integrable w μ) (htheta : Integrable theta μ)
    (hwlo : ∀ x, (1 : ℝ) ≤ w x) (hwtheta : ∀ x, w x ≤ theta x)
    (htheta9 : (∫ x, theta x ∂μ) ≤ 9) :
    IsProbabilityMeasure (referenceTilt μ w) := by
  have hbounds := normalizing_constant_bounds μ w theta hw htheta hwlo hwtheta htheta9
  have hZpos : 0 < ∫ x, w x ∂μ := lt_of_lt_of_le zero_lt_one hbounds.1
  have hZne : (∫ x, w x ∂μ) ≠ 0 := ne_of_gt hZpos
  have hdint : Integrable (fun x => w x / ∫ y, w y ∂μ) μ := by
    simpa [div_eq_mul_inv, mul_comm] using hw.const_mul (∫ y, w y ∂μ)⁻¹
  have hdnonneg : 0 ≤ᵐ[μ] (fun x => w x / ∫ y, w y ∂μ) := by
    filter_upwards [] with x
    exact div_nonneg (by linarith [hwlo x]) hZpos.le
  have hnorm : (∫ x, w x / ∫ y, w y ∂μ ∂μ) = 1 := by
    rw [integral_div, div_self hZne]
  apply isProbabilityMeasure_iff.mpr
  rw [referenceTilt, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hdint hdnonneg, hnorm]
  simp

theorem reference_density_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w theta : Ω → ℝ) (hw : Integrable w μ) (htheta : Integrable theta μ)
    (hwlo : ∀ x, (1 : ℝ) ≤ w x) (hwtheta : ∀ x, w x ≤ theta x)
    (htheta9 : (∫ x, theta x ∂μ) ≤ 9) :
    ∀ x, (1 : ℝ) / 9 ≤ w x / ∫ y, w y ∂μ ∧
      w x / ∫ y, w y ∂μ ≤ theta x := by
  have hbounds := normalizing_constant_bounds μ w theta hw htheta hwlo hwtheta htheta9
  have hZpos : 0 < ∫ x, w x ∂μ := lt_of_lt_of_le zero_lt_one hbounds.1
  intro x
  have htheta0 : 0 ≤ theta x := by linarith [hwlo x, hwtheta x]
  constructor
  · apply (le_div_iff₀ hZpos).2
    nlinarith [hbounds.2, hwlo x]
  · apply (div_le_iff₀ hZpos).2
    have hmul : theta x ≤ theta x * (∫ y, w y ∂μ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hbounds.1 htheta0
    exact (hwtheta x).trans hmul

theorem integral_referenceTilt (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w theta : Ω → ℝ) (hw : Integrable w μ) (htheta : Integrable theta μ)
    (hwlo : ∀ x, (1 : ℝ) ≤ w x) (hwtheta : ∀ x, w x ≤ theta x)
    (htheta9 : (∫ x, theta x ∂μ) ≤ 9) (f : Ω → ℝ) :
    (∫ x, f x ∂referenceTilt μ w) =
      ∫ x, f x * (w x / ∫ y, w y ∂μ) ∂μ := by
  have hbounds := normalizing_constant_bounds μ w theta hw htheta hwlo hwtheta htheta9
  have hZpos : 0 < ∫ x, w x ∂μ := lt_of_lt_of_le zero_lt_one hbounds.1
  have hdmeas : AEMeasurable (fun x => ENNReal.ofReal (w x / ∫ y, w y ∂μ)) μ :=
    (hw.aemeasurable.div_const _).ennreal_ofReal
  have hdtop : ∀ᵐ x ∂μ, ENNReal.ofReal (w x / ∫ y, w y ∂μ) < ∞ := by
    filter_upwards [] with x
    simp
  rw [referenceTilt, integral_withDensity_eq_integral_toReal_smul₀ hdmeas hdtop]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [ENNReal.toReal_ofReal]
  · simp [smul_eq_mul, mul_comm]
  · exact div_nonneg (by linarith [hwlo x]) hZpos.le

end
end RecognitionPhysics.Derivation.Foundation.WilsonTiltedReferenceLaw
