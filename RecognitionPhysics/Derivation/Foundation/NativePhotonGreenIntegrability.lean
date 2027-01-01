import RecognitionPhysics.Derivation.Foundation.NativePhotonInfraredIntegrability
import RecognitionPhysics.Derivation.Foundation.NativePhotonUnitEdgeProfile
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGreenIntegrability

open MeasureTheory Set
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonInfraredIntegrability NativePhotonUnitEdgeProfile NativePhotonTensorInsertion
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def absInvTwoThird (x : ℝ) : ℝ := |x| ^ (-(2 / 3 : ℝ))

theorem absInvTwoThird_intervalIntegrable :
    IntervalIntegrable absInvTwoThird volume (-Real.pi) Real.pi := by
  have hp : IntervalIntegrable absInvTwoThird volume 0 Real.pi := by
    have hr : IntervalIntegrable (fun x : ℝ => x ^ (-(2 / 3 : ℝ)))
        volume 0 Real.pi :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    apply hr.congr
    intro x hx
    rw [uIoc_of_le Real.pi_pos.le] at hx
    simp only [absInvTwoThird, abs_of_nonneg hx.1.le]
  have hn : IntervalIntegrable absInvTwoThird volume (-Real.pi) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg
      (f := absInvTwoThird) (a := (0 : ℝ)) (b := Real.pi)).mp hp
    simpa only [neg_zero, absInvTwoThird, abs_neg] using h.symm
  exact hn.trans hp

theorem absInvTwoThird_integrable : Integrable absInvTwoThird angleMeasure := by
  have h : IntegrableOn absInvTwoThird (Ioc (-Real.pi) Real.pi) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by linarith [Real.pi_pos])).mp absInvTwoThird_intervalIntegrable
  rw [angleMeasure_eq]
  exact h.smul_measure (ENNReal.inv_ne_top.mpr
    (ENNReal.ofReal_ne_zero_iff.mpr (by linarith [Real.pi_pos])))

theorem three_coordinate_majorant_integrable :
    Integrable (fun k : Momentum => ∏ a : Fin 3, absInvTwoThird (k a)) momentumMeasure :=
  Integrable.fintype_prod (fun _ : Fin 3 => absInvTwoThird_integrable)

theorem each_coordinate_sq_le_symbol (k : Momentum)
    (hk : ∀ a : Fin 3, |k a| ≤ Real.pi) (a : Fin 3) :
    |k a| ^ 2 ≤ Real.pi ^ 2 * latticeSymbol k := by
  have hp : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hc := Real.cos_le_one_sub_mul_cos_sq (hk a)
  have hd : 2 * (k a) ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos (k a) := by
    calc
      _ = (2 / Real.pi ^ 2) * (k a) ^ 2 := by ring
      _ ≤ _ := by linarith
  have hd' := (div_le_iff₀ hp).mp hd
  have hs := Finset.single_le_sum
    (fun b (_ : b ∈ (Finset.univ : Finset (Fin 3))) =>
      sub_nonneg.mpr (Real.cos_le_one (k b))) (Finset.mem_univ a)
  have hs' := mul_le_mul_of_nonneg_left hs hp.le
  rw [sq_abs]
  unfold latticeSymbol
  nlinarith [sq_nonneg (k a)]

theorem product_two_thirds_le_symbol (k : Momentum)
    (hk : ∀ a : Fin 3, |k a| ≤ Real.pi) :
    (∏ a : Fin 3, |k a| ^ (2 / 3 : ℝ)) ≤ Real.pi ^ 2 * latticeSymbol k := by
  let Q : ℝ := Real.pi ^ 2 * latticeSymbol k
  have hQ : 0 ≤ Q := mul_nonneg (sq_nonneg _) (latticeSymbol_nonneg _)
  have he (a : Fin 3) : |k a| ^ (2 / 3 : ℝ) ≤ Q ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (sq_nonneg |k a|)
      (each_coordinate_sq_le_symbol k hk a) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have heq : (|k a| ^ 2) ^ (1 / 3 : ℝ) = |k a| ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg (k a))]
      norm_num
    rwa [heq] at h
  calc
    (∏ a : Fin 3, |k a| ^ (2 / 3 : ℝ)) ≤ ∏ _a : Fin 3, Q ^ (1 / 3 : ℝ) :=
      Finset.prod_le_prod (fun a _ => Real.rpow_nonneg (abs_nonneg _) _) (fun a _ => he a)
    _ = (Q ^ (1 / 3 : ℝ)) ^ 3 := by simp
    _ = Q := by
      simpa only [one_div] using Real.rpow_inv_natCast_pow hQ (show (3 : ℕ) ≠ 0 by norm_num)

theorem inverse_symbol_ae_le : ∀ᵐ k ∂momentumMeasure,
    (latticeSymbol k)⁻¹ ≤ Real.pi ^ 2 * (∏ a : Fin 3, absInvTwoThird (k a)) := by
  filter_upwards [momentum_ae_cube, momentum_ae_coordinates_ne_zero,
    NativePhotonUnitEdgeProfile.latticeSymbol_ae_pos] with k hk hn hl
  let P : ℝ := ∏ a : Fin 3, |k a| ^ (2 / 3 : ℝ)
  have hP : 0 < P := Finset.prod_pos fun a _ => Real.rpow_pos_of_pos (abs_pos.mpr (hn a)) _
  have hp := product_two_thirds_le_symbol k hk
  have hi : (latticeSymbol k)⁻¹ ≤ Real.pi ^ 2 / P := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hl hP).mpr
    simpa only [one_mul, P] using hp
  have hiP : P⁻¹ = ∏ a : Fin 3, absInvTwoThird (k a) := by
    simp only [P, absInvTwoThird, Real.rpow_neg (abs_nonneg _), Finset.prod_inv_distrib]
  simpa only [div_eq_mul_inv, hiP] using hi

theorem inverse_symbol_integrable :
    Integrable (fun k : Momentum => (latticeSymbol k)⁻¹) momentumMeasure := by
  apply (three_coordinate_majorant_integrable.const_mul (Real.pi ^ 2)).mono'
  · exact latticeSymbol_continuous.measurable.inv.aestronglyMeasurable
  · filter_upwards [inverse_symbol_ae_le] with k hk
    simpa only [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (latticeSymbol_nonneg k))]
      using hk

theorem inverse_symbol_sector_one_integrable :
    Integrable (fun k : OneMomentum => (latticeSymbol (k 0))⁻¹) (sectorMeasure 1) :=
  (measurePreserving_eval (μ := fun _ : Fin 1 => momentumMeasure) (0 : Fin 1)).integrable_comp_of_integrable
    inverse_symbol_integrable

def greenSelf : ℝ := ∫ k : Momentum, (latticeSymbol k)⁻¹ ∂momentumMeasure

theorem greenSelf_nonneg : 0 ≤ greenSelf :=
  integral_nonneg fun k => inv_nonneg.mpr (latticeSymbol_nonneg k)

abbrev LatticeSite := Fin 3 → ℤ
abbrev Charge := LatticeSite →₀ ℝ

def chargeFourier (q : Charge) (k : Momentum) : ℂ :=
  q.sum fun x c => (c : ℂ) * Complex.exp
    (Complex.I * (∑ a : Fin 3, (x a : ℝ) * k a : ℝ))

def chargeL1 (q : Charge) : ℝ := ∑ x ∈ q.support, |q x|

theorem chargeL1_nonneg (q : Charge) : 0 ≤ chargeL1 q :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem chargeFourier_continuous (q : Charge) : Continuous (chargeFourier q) := by
  unfold chargeFourier Finsupp.sum
  fun_prop

theorem chargeFourier_norm_le (q : Charge) (k : Momentum) :
    ‖chargeFourier q k‖ ≤ chargeL1 q := by
  unfold chargeFourier Finsupp.sum chargeL1
  calc
    _ ≤ ∑ x ∈ q.support, ‖(q x : ℂ) * Complex.exp
        (Complex.I * (∑ a : Fin 3, (x a : ℝ) * k a : ℝ))‖ := norm_sum_le _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem chargeFourier_sub (q r : Charge) (k : Momentum) :
    chargeFourier (q - r) k = chargeFourier q k - chargeFourier r k := by
  unfold chargeFourier
  apply Finsupp.sum_sub_index
  intro x b c
  rw [Complex.ofReal_sub, sub_mul]

def longitudinalValue (aE : ℝ) (q : Charge) (k : OneMomentum) : Polarization 1 :=
  (((Real.sqrt (aE / 2) : ℝ) : ℂ) * chargeFourier q (k 0) /
    (latticeSymbol (k 0) : ℂ)) • rowVector k

theorem rowVector_continuous : Continuous (rowVector : OneMomentum → Polarization 1) := by
  unfold rowVector NativePhotonTransverseSector.cubicRow
  fun_prop

theorem longitudinalValue_measurable (aE : ℝ) (q : Charge) :
    Measurable (longitudinalValue aE q) := by
  unfold longitudinalValue
  apply Measurable.smul _ rowVector_continuous.measurable
  exact (measurable_const.mul ((chargeFourier_continuous q).measurable.comp
    (measurable_pi_apply 0))).div (Complex.continuous_ofReal.measurable.comp
      (latticeSymbol_continuous.measurable.comp (measurable_pi_apply 0)))

theorem longitudinalValue_norm_sq {aE : ℝ} (ha : 0 ≤ aE) (q : Charge) (k : OneMomentum) :
    ‖longitudinalValue aE q k‖ ^ 2 =
      (aE / 2) * ‖chargeFourier q (k 0)‖ ^ 2 * (latticeSymbol (k 0))⁻¹ := by
  by_cases hl : latticeSymbol (k 0) = 0
  · simp only [longitudinalValue, hl, Complex.ofReal_zero, div_zero, zero_smul,
      norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), inv_zero, mul_zero]
  rw [longitudinalValue, norm_smul, mul_pow, norm_div, div_pow, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (show 0 ≤ aE / 2 by positivity), Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (latticeSymbol_nonneg _), rowVector_norm_sq]
  field_simp [hl]
  <;> ring

theorem longitudinalValue_memLp {aE : ℝ} (ha : 0 ≤ aE) (q : Charge) :
    MemLp (longitudinalValue aE q) 2 (sectorMeasure 1) := by
  have hm : AEStronglyMeasurable (longitudinalValue aE q) (sectorMeasure 1) :=
    (longitudinalValue_measurable aE q).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (inverse_symbol_sector_one_integrable.const_mul ((aE / 2) * chargeL1 q ^ 2)).mono'
  · exact hm.norm.pow 2
  · exact Filter.Eventually.of_forall fun k => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), longitudinalValue_norm_sq ha]
      have hs : ‖chargeFourier q (k 0)‖ ^ 2 ≤ chargeL1 q ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (chargeL1_nonneg q)).mpr (chargeFourier_norm_le q _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (show 0 ≤ aE / 2 by positivity))
        (inv_nonneg.mpr (latticeSymbol_nonneg _))

def longitudinalField {aE : ℝ} (ha : 0 ≤ aE) (q : Charge) : RawSector 1 :=
  (longitudinalValue_memLp ha q).toLp (longitudinalValue aE q)

theorem longitudinalField_ae {aE : ℝ} (ha : 0 ≤ aE) (q : Charge) :
    longitudinalField ha q =ᵐ[sectorMeasure 1] longitudinalValue aE q :=
  (longitudinalValue_memLp ha q).coeFn_toLp

theorem longitudinalField_sub {aE : ℝ} (ha : 0 ≤ aE) (q r : Charge) :
    longitudinalField ha (q - r) = longitudinalField ha q - longitudinalField ha r := by
  apply Lp.ext
  filter_upwards [longitudinalField_ae ha (q - r), longitudinalField_ae ha q,
    longitudinalField_ae ha r, Lp.coeFn_sub (longitudinalField ha q) (longitudinalField ha r)]
    with k hqr hq hr hsub
  rw [hqr, hsub, Pi.sub_apply, hq, hr]
  simp only [longitudinalValue, chargeFourier_sub, mul_sub, sub_div, sub_smul]

def selfEnergy {aE : ℝ} (ha : 0 ≤ aE) (q : Charge) : ℝ := ‖longitudinalField ha q‖ ^ 2

def crossEnergy {aE : ℝ} (ha : 0 ≤ aE) (q r : Charge) : ℝ :=
  (inner ℂ (longitudinalField ha q) (longitudinalField ha r)).re

def longitudinalCoefficient {aE : ℝ} (ha : 0 ≤ aE) (q r : Charge) : ℝ :=
  selfEnergy ha q + selfEnergy ha r - 2 * crossEnergy ha q r

theorem selfEnergy_nonneg {aE : ℝ} (ha : 0 ≤ aE) (q : Charge) : 0 ≤ selfEnergy ha q :=
  sq_nonneg _

theorem selfEnergy_integral {aE : ℝ} (ha : 0 ≤ aE) (q : Charge) :
    selfEnergy ha q = ∫ k : OneMomentum,
      (aE / 2) * ‖chargeFourier q (k 0)‖ ^ 2 * (latticeSymbol (k 0))⁻¹ ∂sectorMeasure 1 := by
  rw [selfEnergy, l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [longitudinalField_ae ha q] with k hk
  rw [hk, longitudinalValue_norm_sq ha]

theorem chargeFourier_unitPoint (x : LatticeSite) (k : Momentum) :
    chargeFourier (Finsupp.single x (1 : ℝ)) k =
      Complex.exp (Complex.I * (∑ a : Fin 3, (x a : ℝ) * k a : ℝ)) := by
  simp [chargeFourier]

theorem selfEnergy_unitPoint {aE : ℝ} (ha : 0 ≤ aE) (x : LatticeSite) :
    selfEnergy ha (Finsupp.single x (1 : ℝ)) = (aE / 2) * greenSelf := by
  rw [selfEnergy_integral]
  simp only [chargeFourier_unitPoint, Complex.norm_exp_I_mul_ofReal, one_pow, mul_one]
  rw [integral_const_mul]
  congr 1
  exact NativePhotonUnitEdgeProfile.oneMomentum_preserves.integral_comp'
    (fun k : Momentum => (latticeSymbol k)⁻¹)

theorem longitudinalCoefficient_eq_difference {aE : ℝ} (ha : 0 ≤ aE) (q r : Charge) :
    longitudinalCoefficient ha q r = selfEnergy ha (q - r) := by
  unfold longitudinalCoefficient selfEnergy crossEnergy
  rw [longitudinalField_sub, norm_sub_sq (𝕜 := ℂ)]
  change _ = ‖longitudinalField ha q‖ ^ 2 -
    2 * (inner ℂ (longitudinalField ha q) (longitudinalField ha r)).re +
      ‖longitudinalField ha r‖ ^ 2
  ring

theorem longitudinalCoefficient_nonneg {aE : ℝ} (ha : 0 ≤ aE) (q r : Charge) :
    0 ≤ longitudinalCoefficient ha q r := by
  rw [longitudinalCoefficient_eq_difference]
  exact selfEnergy_nonneg ha _

theorem coulombGram_nonnegative {aE : ℝ} (ha : 0 ≤ aE) (q r : Charge) :
    0 ≤ selfEnergy ha q ∧ 0 ≤ selfEnergy ha r ∧
      0 ≤ selfEnergy ha q + selfEnergy ha r - 2 * crossEnergy ha q r :=
  ⟨selfEnergy_nonneg ha q, selfEnergy_nonneg ha r, longitudinalCoefficient_nonneg ha q r⟩

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonGreenIntegrability
