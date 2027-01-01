import RecognitionPhysics.Derivation.Foundation.NativePhotonNumberOperator
import RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveResolvent

set_option autoImplicit false

set_option stderrAsMessages false
noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonMassiveField
open NativePhotonPhysicalField NativePhotonNumberOperator NativePhotonPositiveResolvent
open scoped ENNReal InnerProductSpace Topology
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {CE : ℝ} (hCE : 0 ≤ CE) (nu : ℝ)

def sector (n : ℕ) : Sector n →L[ℂ] Sector n :=
  positiveShift (energy hCE n) (nu * (n : ℝ))

theorem sector_apply (n : ℕ) (f : Sector n) :
    sector hCE nu n f = energy hCE n f + ((nu * (n : ℝ) : ℝ) : ℂ) • f := rfl

theorem sector_isSelfAdjoint (n : ℕ) : IsSelfAdjoint (sector hCE nu n) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (sector hCE nu n f) g = inner ℂ f (sector hCE nu n g)
  simp only [sector_apply, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact congrArg (fun z : ℂ => z + ((nu * (n : ℝ) : ℝ) : ℂ) * inner ℂ f g)
    ((energy_isSelfAdjoint hCE n).isSymmetric f g)

theorem sector_nonneg (hnu : 0 ≤ nu) (n : ℕ) (f : Sector n) :
    0 ≤ (inner ℂ f (sector hCE nu n f)).re := by
  change 0 ≤ RCLike.re (inner ℂ f (sector hCE nu n f))
  rw [inner_re_symm]
  change 0 ≤ (inner ℂ (positiveShift (energy hCE n) (nu * (n : ℝ)) f) f).re
  rw [positiveShift_inner]
  exact add_nonneg (physical_energy_nonneg_left hCE n f)
    (mul_nonneg (mul_nonneg hnu (Nat.cast_nonneg n)) (sq_nonneg _))

theorem sector_number_bound (hnu : 0 < nu) (n : ℕ) (f : Sector n) :
    nu * ‖numberSector n f‖ ≤ ‖sector hCE nu n f‖ := by
  cases n with
  | zero => simp only [numberSector_norm, Nat.cast_zero, zero_mul, mul_zero, norm_nonneg]
  | succ n =>
    have h := positiveShift_coercive (energy hCE (n + 1))
      (physical_energy_nonneg_left hCE (n + 1)) (nu * ((n + 1 : ℕ) : ℝ))
      (mul_pos hnu (by positivity)) f
    simpa only [sector, numberSector_norm, mul_assoc] using h

def operator : Carrier →ₗ.[ℂ] Carrier :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator (sector hCE nu)

theorem operator_domain (ψ : Carrier) :
    ψ ∈ (operator hCE nu).domain ↔
      Memℓp (fun n => sector hCE nu n (ψ n)) 2 := Iff.rfl

theorem operator_apply (ψ : (operator hCE nu).domain) (n : ℕ) :
    operator hCE nu ψ n = sector hCE nu n ((ψ : Carrier) n) := rfl

theorem number_domain_le :
    numberOperator.domain ≤ (operator hCE nu).domain := by
  intro ψ hψ
  have he := (freeEnergy_domain hCE ψ).mp
    (numberOperator_domain_le_freeEnergy_domain hCE hψ)
  have hn : Memℓp (fun n => numberSector n (ψ n)) 2 := hψ
  apply (operator_domain hCE nu ψ).mpr
  have hexpr : (fun n => sector hCE nu n (ψ n)) =
      (fun n => energy hCE n (ψ n)) + (nu : ℂ) • (fun n => numberSector n (ψ n)) := by
    funext n
    simp only [sector_apply, Pi.add_apply, Pi.smul_apply, numberSector_apply,
      Complex.ofReal_mul, Complex.ofReal_natCast, smul_smul]
  rw [hexpr]
  exact he.add (hn.const_smul (nu : ℂ))

theorem domain_le_number (hnu : 0 < nu) :
    (operator hCE nu).domain ≤ numberOperator.domain := by
  intro ψ hψ
  have hm := (operator_domain hCE nu ψ).mp hψ
  have hs : Summable (fun n => ‖sector hCE nu n (ψ n)‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      hm.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hb : ∀ n, ‖numberSector n (ψ n)‖ ^ 2 ≤
      (nu⁻¹)^2 * ‖sector hCE nu n (ψ n)‖ ^ 2 := by
    intro n
    have hn : ‖numberSector n (ψ n)‖ ≤ nu⁻¹ * ‖sector hCE nu n (ψ n)‖ := by
      rw [inv_mul_eq_div]
      apply (le_div_iff₀ hnu).mpr
      simpa only [mul_comm] using sector_number_bound hCE nu hnu n (ψ n)
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hn : Summable (fun n => ‖numberSector n (ψ n)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hb (hs.mul_left ((nu⁻¹)^2))
  change Memℓp (fun n => numberSector n (ψ n)) 2
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hn

theorem operator_domain_eq_number (hnu : 0 < nu) :
    (operator hCE nu).domain = numberOperator.domain :=
  le_antisymm (domain_le_number hCE nu hnu) (number_domain_le hCE nu)

theorem operator_isSelfAdjoint : IsSelfAdjoint (operator hCE nu) :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isSelfAdjoint _ (sector_isSelfAdjoint hCE nu)

theorem operator_isClosed : (operator hCE nu).IsClosed :=
  (operator_isSelfAdjoint hCE nu).isClosed

theorem operator_denseDomain : Dense ((operator hCE nu).domain : Set Carrier) :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_denseDomain _

theorem operator_nonneg (hnu : 0 ≤ nu) (ψ : (operator hCE nu).domain) :
    0 ≤ (inner ℂ (ψ : Carrier) (operator hCE nu ψ)).re :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_nonneg _ (sector_nonneg hCE nu hnu) ψ

theorem operator_action (ψ : numberOperator.domain) :
    operator hCE nu ⟨(ψ : Carrier), number_domain_le hCE nu ψ.property⟩ =
      freeEnergy hCE ⟨(ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩ +
        (nu : ℂ) • numberOperator ψ := by
  apply lp.ext
  funext n
  change sector hCE nu n ((ψ : Carrier) n) =
    energy hCE n ((ψ : Carrier) n) + (nu : ℂ) • ((n : ℂ) • (ψ : Carrier) n)
  simp only [sector_apply, Complex.ofReal_mul, Complex.ofReal_natCast, smul_smul]

theorem operator_number_bound (hnu : 0 < nu) (ψ : (operator hCE nu).domain) :
    nu * ‖numberOperator ⟨(ψ : Carrier), domain_le_number hCE nu hnu ψ.property⟩‖ ≤
      ‖operator hCE nu ψ‖ := by
  let q : Carrier := numberOperator ⟨(ψ : Carrier), domain_le_number hCE nu hnu ψ.property⟩
  let e : Carrier := operator hCE nu ψ
  have hq : HasSum (fun n => ‖q n‖^2) (‖q‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) q
  have he : HasSum (fun n => ‖e n‖^2) (‖e‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) e
  have hp : ∀ n, nu^2 * ‖q n‖^2 ≤ ‖e n‖^2 := by
    intro n
    simpa only [mul_pow] using
      pow_le_pow_left₀ (mul_nonneg hnu.le (norm_nonneg _))
        (sector_number_bound hCE nu hnu n ((ψ : Carrier) n)) 2
  have hs := hasSum_le hp (hq.mul_left (nu^2)) he
  change nu * ‖q‖ ≤ ‖e‖
  apply (sq_le_sq₀ (mul_nonneg hnu.le (norm_nonneg q)) (norm_nonneg e)).mp
  simpa only [mul_pow] using hs

theorem operator_sub_free_norm (ψ : numberOperator.domain) :
    ‖operator hCE nu ⟨(ψ : Carrier), number_domain_le hCE nu ψ.property⟩ -
      freeEnergy hCE ⟨(ψ : Carrier), numberOperator_domain_le_freeEnergy_domain hCE ψ.property⟩‖ =
      |nu| * ‖numberOperator ψ‖ := by
  rw [operator_action]
  simp only [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs]

end RecognitionPhysics.Derivation.Foundation.NativePhotonMassiveField
