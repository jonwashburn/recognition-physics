import RecognitionPhysics.Derivation.Foundation.NativePhotonFockNumberBounds
import Mathlib.Analysis.SpecificLimits.Normed

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialVector

open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonCreation NativePhotonCreationVacuum
open NativePhotonFockOperators NativePhotonFockNumberBounds
open NativePhotonNumberOperator NativePhotonVacuumBound
open scoped ENNReal
noncomputable section

def exponentialSector (g : Sector 1) : (n : ℕ) → Sector n
  | 0 => vacuumSector
  | n + 1 => (1 / ((n + 1 : ℕ) : ℂ)) • createSector n g (exponentialSector g n)

@[simp] theorem exponentialSector_zero (g : Sector 1) :
    exponentialSector g 0 = vacuumSector := rfl

theorem exponentialSector_succ (g : Sector 1) (n : ℕ) :
    exponentialSector g (n + 1) =
      (1 / ((n + 1 : ℕ) : ℂ)) • createSector n g (exponentialSector g n) := rfl

theorem exponentialSector_one (g : Sector 1) : exponentialSector g 1 = g := by
  rw [exponentialSector_succ, exponentialSector_zero, createSector_vacuum]
  simp

theorem factorial_term_succ (a : ℝ) (n : ℕ) :
    a ^ (n + 1) / ((n + 1).factorial : ℝ) =
      (a / ((n + 1 : ℕ) : ℝ)) * (a ^ n / (n.factorial : ℝ)) := by
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, div_mul_div_comm]

theorem exponentialSector_succ_norm_sq_le (g : Sector 1) (n : ℕ) :
    ‖exponentialSector g (n + 1)‖ ^ 2 ≤
      (‖g‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) * ‖exponentialSector g n‖ ^ 2 := by
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc : ‖createSector n g (exponentialSector g n)‖ ^ 2 ≤
      ‖g‖ ^ 2 * (((n + 1 : ℕ) : ℝ) * ‖exponentialSector g n‖ ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      createSector_norm_sq_le n g (exponentialSector g n)
  calc
    ‖exponentialSector g (n + 1)‖ ^ 2 =
        (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 * ‖createSector n g (exponentialSector g n)‖ ^ 2 := by
      rw [exponentialSector_succ, norm_smul, norm_div,
        norm_one, Complex.norm_natCast, mul_pow]
    _ ≤ (1 / ((n + 1 : ℕ) : ℝ)) ^ 2 *
        (‖g‖ ^ 2 * (((n + 1 : ℕ) : ℝ) * ‖exponentialSector g n‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ = (‖g‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) * ‖exponentialSector g n‖ ^ 2 := by
      field_simp [ne_of_gt hn] <;> ring

theorem exponentialSector_norm_sq_le (g : Sector 1) (n : ℕ) :
    ‖exponentialSector g n‖ ^ 2 ≤ (‖g‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero =>
      simp only [exponentialSector_zero, vacuumSector_norm,
        one_pow, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, le_refl]
  | succ n ih =>
      calc
        ‖exponentialSector g (n + 1)‖ ^ 2 ≤
            (‖g‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) * ‖exponentialSector g n‖ ^ 2 :=
          exponentialSector_succ_norm_sq_le g n
        _ ≤ (‖g‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) *
            ((‖g‖ ^ 2) ^ n / (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        _ = (‖g‖ ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) :=
          (factorial_term_succ (‖g‖ ^ 2) n).symm

theorem summable_exponentialSector_norm_sq (g : Sector 1) :
    Summable (fun n => ‖exponentialSector g n‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (exponentialSector_norm_sq_le g)
    (Real.summable_pow_div_factorial (‖g‖ ^ 2))

theorem exponentialSector_memℓp (g : Sector 1) : Memℓp (exponentialSector g) 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_exponentialSector_norm_sq g

def exponentialVector (g : Sector 1) : Carrier :=
  ⟨exponentialSector g, exponentialSector_memℓp g⟩

@[simp] theorem exponentialVector_apply (g : Sector 1) (n : ℕ) :
    exponentialVector g n = exponentialSector g n := rfl

@[simp] theorem exponentialVector_zero (g : Sector 1) :
    exponentialVector g 0 = vacuumSector := rfl

theorem exponentialVector_one (g : Sector 1) : exponentialVector g 1 = g :=
  exponentialSector_one g

theorem exponentialVector_ne_zero (g : Sector 1) : exponentialVector g ≠ 0 := by
  intro hz
  have hzero := congrArg (fun ψ : Carrier => ψ 0) hz
  have hv : vacuumSector = 0 := by
    simpa only [exponentialVector_zero, lp.coeFn_zero, Pi.zero_apply] using hzero
  have hn := congrArg norm hv
  rw [vacuumSector_norm, norm_zero] at hn
  norm_num at hn

theorem exponentialVector_norm_sq_le (g : Sector 1) :
    ‖exponentialVector g‖ ^ 2 ≤ ∑' n : ℕ, (‖g‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  apply hasSum_le _ (hasSum_norm_sq (exponentialVector g))
    (Real.summable_pow_div_factorial (‖g‖ ^ 2)).hasSum
  intro n
  exact exponentialSector_norm_sq_le g n

theorem summable_nat_mul_factorial_term (a : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * (a ^ n / (n.factorial : ℝ))) := by
  apply (summable_nat_add_iff
    (f := fun n : ℕ => (n : ℝ) * (a ^ n / (n.factorial : ℝ))) 1).mp
  have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) *
      (a ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      (fun n : ℕ => a * (a ^ n / (n.factorial : ℝ))) := by
    funext n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [factorial_term_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hn, hf] <;> ring
  rw [heq]
  exact (Real.summable_pow_div_factorial a).mul_left a

theorem summable_nat_sq_mul_factorial_term (a : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) ^ 2 * (a ^ n / (n.factorial : ℝ))) := by
  apply (summable_nat_add_iff
    (f := fun n : ℕ => (n : ℝ) ^ 2 * (a ^ n / (n.factorial : ℝ))) 1).mp
  have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 *
      (a ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      (fun n : ℕ => a * ((n : ℝ) * (a ^ n / (n.factorial : ℝ)) +
        a ^ n / (n.factorial : ℝ))) := by
    funext n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [factorial_term_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hn, hf] <;> ring
  rw [heq]
  exact ((summable_nat_mul_factorial_term a).add
    (Real.summable_pow_div_factorial a)).mul_left a

theorem summable_numberSector_exponentialVector_norm_sq (g : Sector 1) :
    Summable (fun n => ‖numberSector n (exponentialVector g n)‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => ?_) (summable_nat_sq_mul_factorial_term (‖g‖ ^ 2))
  rw [numberSector_norm, mul_pow]
  exact mul_le_mul_of_nonneg_left (exponentialSector_norm_sq_le g n) (sq_nonneg (n : ℝ))

theorem exponentialVector_mem_numberOperator (g : Sector 1) :
    exponentialVector g ∈ numberOperator.domain := by
  change Memℓp (fun n => numberSector n (exponentialVector g n)) 2
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    summable_numberSector_exponentialVector_norm_sq g

theorem exponentialVector_hasFiniteNumber (g : Sector 1) :
    HasFiniteNumber (exponentialVector g) :=
  numberOperator_hasFiniteNumber ⟨exponentialVector g, exponentialVector_mem_numberOperator g⟩

theorem exponentialVector_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) :
    exponentialVector g ∈ (freeEnergy hCE).domain :=
  mem_freeEnergy_domain_of_mem_numberOperator_domain hCE
    (exponentialVector g) (exponentialVector_mem_numberOperator g)

theorem exponentialVector_mem_creation (g h : Sector 1) :
    exponentialVector g ∈ (creation h).domain :=
  finiteNumber_mem_creation h (exponentialVector g) (exponentialVector_hasFiniteNumber g)

theorem exponentialVector_mem_annihilation (g h : Sector 1) :
    exponentialVector g ∈ (annihilation h).domain :=
  finiteNumber_mem_annihilation h (exponentialVector g) (exponentialVector_hasFiniteNumber g)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialVector
