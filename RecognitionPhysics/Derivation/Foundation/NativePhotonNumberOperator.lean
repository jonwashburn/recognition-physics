import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField
import Mathlib.Tactic.NormNum

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonNumberOperator

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure
open NativePhotonFreeField NativePhotonPhysicalField
open scoped ENNReal

noncomputable section

def numberSector (n : ℕ) : Sector n →L[ℂ] Sector n :=
  (n : ℂ) • ContinuousLinearMap.id ℂ (Sector n)

@[simp] theorem numberSector_apply (n : ℕ) (f : Sector n) :
    numberSector n f = (n : ℂ) • f := rfl

theorem numberSector_isSelfAdjoint (n : ℕ) : IsSelfAdjoint (numberSector n) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ ((n : ℂ) • f) g = inner ℂ f ((n : ℂ) • g)
  simp [inner_smul_left, inner_smul_right]

theorem numberSector_nonneg (n : ℕ) (f : Sector n) :
    0 ≤ (inner ℂ f (numberSector n f)).re := by
  rw [numberSector_apply, inner_smul_right]
  simpa [Complex.mul_re] using
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      (inner_self_nonneg (𝕜 := ℂ) (x := f))

theorem numberSector_norm (n : ℕ) (f : Sector n) :
    ‖numberSector n f‖ = (n : ℝ) * ‖f‖ := by
  rw [numberSector_apply, norm_smul]
  simp

theorem numberSector_ae (n : ℕ) (f : Sector n) :
    (numberSector n f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (n : ℂ) • (f : RawSector n) k := by
  change ((n : ℂ) • (f : RawSector n)) =ᵐ[sectorMeasure n] _
  exact Lp.coeFn_smul (n : ℂ) (f : RawSector n)

def numberOperator : Carrier →ₗ.[ℂ] Carrier :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator numberSector

theorem numberOperator_domain (ψ : Carrier) :
    ψ ∈ numberOperator.domain ↔ Memℓp (fun n : ℕ => (n : ℂ) • ψ n) 2 := Iff.rfl

@[simp] theorem numberOperator_apply (ψ : numberOperator.domain) (n : ℕ) :
    numberOperator ψ n = (n : ℂ) • (ψ : Carrier) n := rfl

theorem numberOperator_denseDomain : Dense (numberOperator.domain : Set Carrier) :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_denseDomain numberSector

theorem numberOperator_isSelfAdjoint : IsSelfAdjoint numberOperator :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isSelfAdjoint numberSector numberSector_isSelfAdjoint

theorem numberOperator_isClosed : numberOperator.IsClosed :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isClosed numberSector numberSector_isSelfAdjoint

theorem numberOperator_nonneg (ψ : numberOperator.domain) :
    0 ≤ (inner ℂ (ψ : Carrier) (numberOperator ψ)).re :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_nonneg numberSector numberSector_nonneg ψ

theorem single_mem_numberOperator_domain (n : ℕ) (f : Sector n) :
    lp.single 2 n f ∈ numberOperator.domain :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.single_mem_maximalDomain numberSector n f

theorem numberOperator_single (n : ℕ) (f : Sector n) :
    numberOperator ⟨lp.single 2 n f, single_mem_numberOperator_domain n f⟩ =
      lp.single 2 n ((n : ℂ) • f) :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_single numberSector n f

theorem finite_support_mem_numberOperator_domain
    (ψ : Carrier) (hψ : Set.Finite {n | ψ n ≠ 0}) : ψ ∈ numberOperator.domain :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.finite_support_mem_maximalDomain numberSector ψ hψ

theorem energy_norm_le {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    ‖energy hCE n f‖ ≤ (n : ℝ) * band CE * ‖f‖ := by
  change ‖sectorOperator hCE n (f : RawSector n)‖ ≤
    (n : ℝ) * band CE * ‖(f : RawSector n)‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [sectorOperator_ae hCE n (f : RawSector n)] with k hk
  rw [hk, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sectorEnergy_nonneg hCE n k)]
  exact mul_le_mul_of_nonneg_right (sectorEnergy_le hCE n k) (norm_nonneg _)

theorem energy_norm_le_number {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    ‖energy hCE n f‖ ≤ band CE * ‖numberSector n f‖ := by
  rw [numberSector_norm]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using energy_norm_le hCE n f

theorem energy_norm_sq_le_number {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    ‖energy hCE n f‖ ^ 2 ≤ (band CE) ^ 2 * ‖numberSector n f‖ ^ 2 := by
  calc
    ‖energy hCE n f‖ ^ 2 ≤ (band CE * ‖numberSector n f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (energy_norm_le_number hCE n f) 2
    _ = (band CE) ^ 2 * ‖numberSector n f‖ ^ 2 := mul_pow _ _ _

theorem mem_freeEnergy_domain_of_mem_numberOperator_domain {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) (hψ : ψ ∈ numberOperator.domain) : ψ ∈ (freeEnergy hCE).domain := by
  have hnum : Memℓp (fun n => numberSector n (ψ n)) 2 := hψ
  have hsum : Summable (fun n => ‖numberSector n (ψ n)‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hnum.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have henergy : Summable (fun n => ‖energy hCE n (ψ n)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _)
      (fun n => energy_norm_sq_le_number hCE n (ψ n)) (hsum.mul_left ((band CE) ^ 2))
  apply (freeEnergy_domain hCE ψ).mpr
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using henergy

theorem numberOperator_domain_le_freeEnergy_domain {CE : ℝ} (hCE : 0 ≤ CE) :
    numberOperator.domain ≤ (freeEnergy hCE).domain := by
  intro ψ hψ
  exact mem_freeEnergy_domain_of_mem_numberOperator_domain hCE ψ hψ

theorem freeEnergy_norm_le_numberOperator {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : numberOperator.domain) :
    ‖freeEnergy hCE ⟨(ψ : Carrier),
        numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩‖ ≤
      band CE * ‖numberOperator ψ‖ := by
  let e : Carrier := freeEnergy hCE
    ⟨(ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩
  let q : Carrier := numberOperator ψ
  have he : HasSum (fun n => ‖e n‖ ^ 2) (‖e‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) e
  have hq : HasSum (fun n => ‖q n‖ ^ 2) (‖q‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) q
  have hpoint : ∀ n, ‖e n‖ ^ 2 ≤ (band CE) ^ 2 * ‖q n‖ ^ 2 := by
    intro n
    exact energy_norm_sq_le_number hCE n ((ψ : Carrier) n)
  have hsq : ‖e‖ ^ 2 ≤ (band CE) ^ 2 * ‖q‖ ^ 2 :=
    hasSum_le hpoint he (hq.mul_left ((band CE) ^ 2))
  change ‖e‖ ≤ band CE * ‖q‖
  apply (sq_le_sq₀ (norm_nonneg e) (mul_nonneg (band_nonneg hCE) (norm_nonneg q))).mp
  simpa only [mul_pow] using hsq

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonNumberOperator
