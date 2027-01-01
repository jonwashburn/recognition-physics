import RecognitionPhysics.Derivation.Foundation.NativePhotonChargeParseval
import RecognitionPhysics.Derivation.Foundation.NativePhotonUnitChargeEdgeCoulomb

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSquareCoulombBound
open MeasureTheory NativePhotonDispersion NativePhotonMomentumMeasure
open NativePhotonFreeField NativePhotonGreenIntegrability NativePhotonChargeParseval
open NativePhotonUnitChargeEdgeCoulomb
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1000000

def axisSymbol (a : Fin 3) (k : Momentum) : ℝ := 2 * (1 - Real.cos (k a))

theorem axisSymbol_nonneg (a : Fin 3) (k : Momentum) : 0 ≤ axisSymbol a k := by
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))

theorem axisSymbol_integrable (a : Fin 3) : Integrable (axisSymbol a) momentumMeasure := by
  apply (integrable_const (4 : ℝ)).mono'
  · exact (show Continuous (axisSymbol a) by unfold axisSymbol; fun_prop).aestronglyMeasurable
  · filter_upwards [] with k
    rw [Real.norm_eq_abs, abs_of_nonneg (axisSymbol_nonneg a k)]
    unfold axisSymbol
    linarith [Real.neg_one_le_cos (k a)]

theorem axisSymbol_integral (a : Fin 3) :
    (∫ k : Momentum, axisSymbol a k ∂momentumMeasure) = 2 := by
  let x : LatticeSite := Pi.single a 1
  have hx : x ≠ 0 := by
    intro h
    have h0 := congrArg (fun y : LatticeSite => y a) h
    simp [x] at h0
  have hf (k : Momentum) : character x k = Complex.exp (Complex.I * (k a : ℂ)) := by
    simp [character, x, Pi.single_apply]
  have hi := character_integral x
  rw [if_neg hx] at hi
  have hr := congrArg Complex.re hi
  have hcos : (∫ k : Momentum, Real.cos (k a) ∂momentumMeasure) = 0 := by
    change RCLike.re (∫ k : Momentum, character x k ∂momentumMeasure) = 0 at hr
    rw [← integral_re (character_integrable x)] at hr
    change (∫ k : Momentum, (character x k).re ∂momentumMeasure) = 0 at hr
    simpa only [hf, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re, Complex.zero_re] using hr
  have hci : Integrable (fun k : Momentum => Real.cos (k a)) momentumMeasure := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (Real.continuous_cos.comp (continuous_apply a)).aestronglyMeasurable
    · filter_upwards [] with k
      simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (k a)
  rw [show axisSymbol a = fun k : Momentum => 2 * (1 - Real.cos (k a)) from rfl,
    integral_const_mul, integral_sub (integrable_const 1) hci, hcos]
  simp

def squareCharge (x : LatticeSite) : Charge :=
  (pointCharge x - pointCharge (neighbor x 0)) -
    (pointCharge (neighbor x 1) - pointCharge (neighbor (neighbor x 1) 0))

theorem squareCharge_fourier (x : LatticeSite) (k : Momentum) :
    chargeFourier (squareCharge x) k = phase x k *
      NativePhotonTransverseSector.cubicRow 1 0 1 (fun _ => k) *
      NativePhotonTransverseSector.cubicRow 1 0 0 (fun _ => k) := by
  rw [squareCharge, chargeFourier_sub, chargeFourier_edge, chargeFourier_edge,
    phase_neighbor]
  unfold NativePhotonTransverseSector.cubicRow
  ring

theorem squareCharge_fourier_norm_sq (x : LatticeSite) (k : Momentum) :
    ‖chargeFourier (squareCharge x) k‖ ^ 2 = axisSymbol 0 k * axisSymbol 1 k := by
  rw [squareCharge_fourier, norm_mul, norm_mul, phase_norm, one_mul, mul_pow,
    NativePhotonUnitEdgeProfile.cubicRow_norm_sq,
    NativePhotonUnitEdgeProfile.cubicRow_norm_sq]
  change axisSymbol 1 k * axisSymbol 0 k = _
  ring

theorem square_density_le (x : LatticeSite) (k : Momentum) :
    ‖chargeFourier (squareCharge x) k‖ ^ 2 / latticeSymbol k ≤
      (axisSymbol 0 k + axisSymbol 1 k) / 4 := by
  rw [squareCharge_fourier_norm_sq]
  have hx := axisSymbol_nonneg 0 k
  have hy := axisSymbol_nonneg 1 k
  have hz := axisSymbol_nonneg 2 k
  have hl : latticeSymbol k = axisSymbol 0 k + axisSymbol 1 k + axisSymbol 2 k := by
    simp [latticeSymbol, axisSymbol, Fin.sum_univ_three]
    ring
  by_cases hzero : latticeSymbol k = 0
  · rw [hzero, div_zero]
    positivity
  · have hp : 0 < latticeSymbol k := lt_of_le_of_ne (latticeSymbol_nonneg k) (Ne.symm hzero)
    apply (div_le_iff₀ hp).2
    rw [hl]
    nlinarith [sq_nonneg (axisSymbol 0 k - axisSymbol 1 k),
      mul_nonneg (add_nonneg hx hy) hz]

theorem squareCharge_selfEnergy_le {aE : ℝ} (ha : 0 ≤ aE) (x : LatticeSite) :
    selfEnergy ha (squareCharge x) ≤ aE / 2 := by
  rw [selfEnergy_integral]
  have hm := NativePhotonUnitEdgeProfile.oneMomentum_preserves.integral_comp'
    (fun k : Momentum => (aE/2) * ‖chargeFourier (squareCharge x) k‖ ^ 2 *
      (latticeSymbol k)⁻¹)
  change (∫ k : Fin 1 → Momentum,
    (aE/2) * ‖chargeFourier (squareCharge x) (k 0)‖ ^ 2 *
      (latticeSymbol (k 0))⁻¹ ∂sectorMeasure 1) = _ at hm
  rw [hm]
  calc
    _ ≤ ∫ k : Momentum, (aE/8) * (axisSymbol 0 k + axisSymbol 1 k) ∂momentumMeasure := by
      apply integral_mono_ae (coulomb_density_integrable ha _)
        (((axisSymbol_integrable 0).add (axisSymbol_integrable 1)).const_mul _)
      filter_upwards [] with k
      have h := mul_le_mul_of_nonneg_left (square_density_le x k)
        (by positivity : 0 ≤ aE/2)
      convert h using 1 <;> simp only [div_eq_mul_inv, Pi.add_apply] <;> ring
    _ = aE/2 := by
      rw [integral_const_mul, integral_add (axisSymbol_integrable 0)
        (axisSymbol_integrable 1), axisSymbol_integral, axisSymbol_integral]
      ring

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonSquareCoulombBound
