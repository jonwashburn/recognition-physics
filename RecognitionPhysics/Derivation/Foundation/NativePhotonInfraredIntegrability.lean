import RecognitionPhysics.Derivation.Foundation.NativePhotonMomentumMeasure
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonInfraredIntegrability

open MeasureTheory Set
open NativePhotonDispersion NativePhotonMomentumMeasure
open scoped ENNReal BigOperators

noncomputable section

def absInvSqrt (x : ℝ) : ℝ := (Real.sqrt |x|)⁻¹

theorem absInvSqrt_intervalIntegrable :
    IntervalIntegrable absInvSqrt volume (-Real.pi) Real.pi := by
  have hp : IntervalIntegrable absInvSqrt volume 0 Real.pi := by
    have hr : IntervalIntegrable (fun x : ℝ => x ^ (-(1 / 2 : ℝ)))
        volume 0 Real.pi :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    apply hr.congr
    intro x hx
    rw [uIoc_of_le Real.pi_pos.le] at hx
    rw [absInvSqrt, abs_of_nonneg hx.1.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hx.1.le]
  have hn : IntervalIntegrable absInvSqrt volume (-Real.pi) 0 := by
    have ht := (IntervalIntegrable.iff_comp_neg
      (f := absInvSqrt) (a := (0 : ℝ)) (b := Real.pi)).mp hp
    simpa only [neg_zero, absInvSqrt, abs_neg] using ht.symm
  exact hn.trans hp

theorem absInvSqrt_integrable : Integrable absInvSqrt angleMeasure := by
  have hi : IntegrableOn absInvSqrt (Ioc (-Real.pi) Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith [Real.pi_pos])).mp absInvSqrt_intervalIntegrable
  rw [angleMeasure_eq]
  exact hi.smul_measure (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (by linarith [Real.pi_pos])))

theorem two_coordinate_majorant_integrable :
    Integrable (fun k : Momentum => absInvSqrt (k 0) * absInvSqrt (k 1))
      momentumMeasure := by
  have hi : ∀ a : Fin 3,
      Integrable (fun x : ℝ => if a = 2 then 1 else absInvSqrt x) angleMeasure := by
    intro a
    by_cases ha : a = 2
    · simpa only [ha, if_true] using (integrable_const (1 : ℝ) :
        Integrable (fun _ : ℝ => (1 : ℝ)) angleMeasure)
    · simpa only [ha, if_false] using absInvSqrt_integrable
  simpa [momentumMeasure, Fin.prod_univ_three] using
    (Integrable.fintype_prod hi)

theorem momentum_ae_cube :
    ∀ᵐ k ∂momentumMeasure, ∀ a : Fin 3, |k a| ≤ Real.pi := by
  have h : ∀ᵐ k ∂momentumMeasure, ∀ a : Fin 3,
      k a ∈ Ioc (-Real.pi) Real.pi :=
    ae_all_iff.mpr fun a =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 => angleMeasure)
        (i := a)) angleMeasure_ae_mem
  filter_upwards [h] with k hk
  intro a
  exact abs_le.mpr ⟨(hk a).1.le, (hk a).2⟩

theorem momentum_ae_coordinates_ne_zero :
    ∀ᵐ k ∂momentumMeasure, ∀ a : Fin 3, k a ≠ 0 :=
  ae_all_iff.mpr fun a =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 => angleMeasure)
      (i := a)) angleMeasure_ae_ne_zero

theorem coordinate_square_le_symbol (k : Momentum)
    (hk : ∀ a : Fin 3, |k a| ≤ Real.pi) :
    (k 0) ^ 2 + (k 1) ^ 2 ≤ Real.pi ^ 2 * latticeSymbol k := by
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hc (a : Fin 3) : 2 * (k a) ^ 2 ≤ Real.pi ^ 2 * (1 - Real.cos (k a)) := by
    have h := Real.cos_le_one_sub_mul_cos_sq (hk a)
    have hd : 2 * (k a) ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos (k a) := by
      calc
        2 * (k a) ^ 2 / Real.pi ^ 2 = (2 / Real.pi ^ 2) * (k a) ^ 2 := by ring
        _ ≤ 1 - Real.cos (k a) := by linarith
    simpa only [mul_comm] using (div_le_iff₀ hp).mp hd
  have hrest := mul_nonneg hp.le (sub_nonneg.mpr (Real.cos_le_one (k 2)))
  have h0 := hc 0
  have h1 := hc 1
  simp only [latticeSymbol, Fin.sum_univ_three]
  nlinarith [sq_nonneg (k 0), sq_nonneg (k 1)]

theorem sqrt_product_le_symbol (k : Momentum)
    (hk : ∀ a : Fin 3, |k a| ≤ Real.pi) :
    Real.sqrt |k 0| * Real.sqrt |k 1| ≤ Real.pi * Real.sqrt (latticeSymbol k) := by
  have hab : |k 0| * |k 1| ≤ (k 0) ^ 2 + (k 1) ^ 2 := by
    nlinarith [sq_nonneg (|k 0| - |k 1|), sq_abs (k 0), sq_abs (k 1)]
  have hbase := hab.trans (coordinate_square_le_symbol k hk)
  have hx := Real.sq_sqrt (abs_nonneg (k 0))
  have hy := Real.sq_sqrt (abs_nonneg (k 1))
  have hl := Real.sq_sqrt (latticeSymbol_nonneg k)
  have hprod : (Real.sqrt |k 0| * Real.sqrt |k 1|) ^ 2 = |k 0| * |k 1| := by
    rw [mul_pow, hx, hy]
  have hs : (Real.pi * Real.sqrt (latticeSymbol k)) ^ 2 =
      Real.pi ^ 2 * latticeSymbol k := by rw [mul_pow, hl]
  have hn := mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg (latticeSymbol k))
  have hn' := mul_nonneg (Real.sqrt_nonneg |k 0|) (Real.sqrt_nonneg |k 1|)
  apply (sq_le_sq₀ hn' hn).mp
  rw [hprod, hs]
  exact hbase

theorem inverse_sqrt_symbol_ae_le :
    ∀ᵐ k ∂momentumMeasure,
      (Real.sqrt (latticeSymbol k))⁻¹ ≤
        Real.pi * (absInvSqrt (k 0) * absInvSqrt (k 1)) := by
  filter_upwards [momentum_ae_cube, momentum_ae_coordinates_ne_zero] with k hk hn
  have hx : 0 < Real.sqrt |k 0| := Real.sqrt_pos.mpr (abs_pos.mpr (hn 0))
  have hy : 0 < Real.sqrt |k 1| := Real.sqrt_pos.mpr (abs_pos.mpr (hn 1))
  have hprod := sqrt_product_le_symbol k hk
  have hl : 0 < Real.sqrt (latticeSymbol k) := by
    have hp := lt_of_lt_of_le (mul_pos hx hy) hprod
    exact (mul_pos_iff_of_pos_left Real.pi_pos).mp hp
  calc
    (Real.sqrt (latticeSymbol k))⁻¹ = 1 / Real.sqrt (latticeSymbol k) := by ring
    _ ≤ Real.pi / (Real.sqrt |k 0| * Real.sqrt |k 1|) :=
      (div_le_div_iff₀ hl (mul_pos hx hy)).mpr (by simpa only [one_mul] using hprod)
    _ = Real.pi * (absInvSqrt (k 0) * absInvSqrt (k 1)) := by
      simp only [absInvSqrt, div_eq_mul_inv, mul_inv_rev]
      ring

theorem inverse_sqrt_symbol_integrable :
    Integrable (fun k : Momentum => (Real.sqrt (latticeSymbol k))⁻¹) momentumMeasure := by
  apply (two_coordinate_majorant_integrable.const_mul Real.pi).mono'
  · exact latticeSymbol_continuous.measurable.sqrt.inv.aestronglyMeasurable
  · filter_upwards [inverse_sqrt_symbol_ae_le] with k hk
    simpa only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      using hk

theorem inverse_sqrt_sector_one_integrable :
    Integrable (fun k : Fin 1 → Momentum =>
      (Real.sqrt (latticeSymbol (k 0)))⁻¹) (sectorMeasure 1) := by
  exact (measurePreserving_eval
    (μ := fun _ : Fin 1 => momentumMeasure) (0 : Fin 1)).integrable_comp_of_integrable
      inverse_sqrt_symbol_integrable

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonInfraredIntegrability
