import RecognitionPhysics.Derivation.Cost.RawContactSlopeControl
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
namespace RecognitionPhysics.Derivation.Cost.RawContactSlopeIncrement

open MeasureTheory Filter
open RecognitionPhysics.Cost.RawContactTail
open scoped Topology
set_option autoImplicit false

def slopeIncrement (x : ℝ) : ℝ := rawXSlope (x + 1) - rawXSlope x

def incrementPrimitive (x : ℝ) : ℝ := rawX (x + 1) - rawX x

theorem continuous_rawXSlope : Continuous rawXSlope :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_rawXSlope x).continuousAt

theorem slopeIncrement_nonneg (x : ℝ) : 0 ≤ slopeIncrement x := by
  have hm : Monotone rawXSlope := monotone_of_hasDerivAt_nonneg
    hasDerivAt_rawXSlope (fun y => (rawXCurvature_bounds y).1)
  exact sub_nonneg.mpr (hm (by linarith))

theorem continuous_slopeIncrement : Continuous slopeIncrement :=
  (continuous_rawXSlope.comp (continuous_id.add continuous_const)).sub
    continuous_rawXSlope

theorem hasDerivAt_incrementPrimitive (x : ℝ) :
    HasDerivAt incrementPrimitive (slopeIncrement x) x := by
  have hs : HasDerivAt (fun y : ℝ => rawX (y + 1)) (rawXSlope (x + 1)) x := by
    simpa only [Function.comp_def, one_mul, mul_one] using
      (hasDerivAt_rawX (x + 1)).comp x ((hasDerivAt_id x).add_const 1)
  exact hs.sub (hasDerivAt_rawX x)

theorem incrementPrimitive_bounds (x : ℝ) :
    0 ≤ incrementPrimitive x ∧ incrementPrimitive x ≤ 1 := by
  have hi : IntervalIntegrable rawXSlope volume x (x + 1) :=
    continuous_rawXSlope.intervalIntegrable x (x + 1)
  have he : (∫ t in x..x + 1, rawXSlope t) = incrementPrimitive x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_rawX t) hi
  constructor
  · rw [← he]
    exact intervalIntegral.integral_nonneg_of_forall (by linarith) rawXSlope_nonneg
  · have hu := intervalIntegral.integral_mono_on (show x ≤ x + 1 by linarith)
      hi (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ))
        volume x (x + 1)) (fun t _ => rawXSlope_le_one t)
    simpa only [he, intervalIntegral.integral_const, sub_self, add_sub_cancel_left,
      smul_eq_mul, mul_one] using hu

theorem interval_slopeIncrement_le_one (a b : ℝ) :
    (∫ x in a..b, slopeIncrement x) ≤ 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_incrementPrimitive x)
    (continuous_slopeIncrement.intervalIntegrable a b)]
  linarith [(incrementPrimitive_bounds a).1, (incrementPrimitive_bounds b).2]

theorem slopeIncrement_integrable : Integrable slopeIncrement := by
  apply integrable_of_intervalIntegral_norm_bounded (1 : ℝ)
    (fun r : ℝ => continuous_slopeIncrement.integrableOn_Ioc)
    tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
  exact Eventually.of_forall fun r => by
    simpa only [Real.norm_of_nonneg (slopeIncrement_nonneg _)] using
      interval_slopeIncrement_le_one (-r) r

theorem integral_slopeIncrement_le_one : (∫ x : ℝ, slopeIncrement x) ≤ 1 := by
  exact le_of_tendsto'
    (intervalIntegral_tendsto_integral slopeIncrement_integrable
      tendsto_neg_atTop_atBot (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop))
    (fun r => interval_slopeIncrement_le_one (-r) r)

end RecognitionPhysics.Derivation.Cost.RawContactSlopeIncrement
