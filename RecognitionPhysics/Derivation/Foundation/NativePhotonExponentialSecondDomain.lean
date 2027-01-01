import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationCommutation
import RecognitionPhysics.Derivation.Foundation.NativePhotonNumberOperator

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialSecondDomain

open NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonExponentialVector NativePhotonCreationCommutation
open NativePhotonFockNumberBounds NativePhotonNumberOperator
open scoped ENNReal

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem summable_nat_cube_mul_factorial_term (a : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) ^ 3 * (a ^ n / (n.factorial : ℝ))) := by
  apply (summable_nat_add_iff
    (f := fun n : ℕ => (n : ℝ) ^ 3 * (a ^ n / (n.factorial : ℝ))) 1).mp
  have heq : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 *
      (a ^ (n + 1) / ((n + 1).factorial : ℝ))) =
      (fun n : ℕ => a * ((n : ℝ) ^ 2 * (a ^ n / (n.factorial : ℝ)) +
        2 * ((n : ℝ) * (a ^ n / (n.factorial : ℝ))) +
        a ^ n / (n.factorial : ℝ))) := by
    funext n
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    rw [factorial_term_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp [hn, hf] <;> ring
  rw [heq]
  exact (((summable_nat_sq_mul_factorial_term a).add
    ((summable_nat_mul_factorial_term a).mul_left 2)).add
      (Real.summable_pow_div_factorial a)).mul_left a

theorem summable_succ_cube_mul_factorial_term (a : ℝ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 3 *
      (a ^ n / (n.factorial : ℝ))) := by
  have h := (((summable_nat_cube_mul_factorial_term a).add
    ((summable_nat_sq_mul_factorial_term a).mul_left 3)).add
      ((summable_nat_mul_factorial_term a).mul_left 3)).add
        (Real.summable_pow_div_factorial a)
  convert h using 1
  ext n
  simp only [Nat.cast_add, Nat.cast_one]
  ring

theorem summable_numberSector_creation_exponential_norm_sq
    (g h : Sector 1) :
    Summable (fun n => ‖numberSector n
      ((creation h ⟨exponentialVector g,
        exponentialVector_mem_creation g h⟩) n)‖ ^ 2) := by
  apply (summable_nat_add_iff 1).mp
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    (fun n => ?_)
    ((summable_succ_cube_mul_factorial_term (‖g‖ ^ 2)).mul_left (‖h‖ ^ 2))
  rw [numberSector_norm]
  change (((n + 1 : ℕ) : ℝ) *
      ‖createSector n h (exponentialSector g n)‖) ^ 2 ≤
    ‖h‖ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 3 *
      ((‖g‖ ^ 2) ^ n / (n.factorial : ℝ)))
  have hc : ‖createSector n h (exponentialSector g n)‖ ^ 2 ≤
      ‖h‖ ^ 2 * (((n + 1 : ℕ) : ℝ) *
        ‖exponentialSector g n‖ ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      createSector_norm_sq_le n h (exponentialSector g n)
  have he := exponentialSector_norm_sq_le g n
  calc
    (((n + 1 : ℕ) : ℝ) *
        ‖createSector n h (exponentialSector g n)‖) ^ 2 =
        ((n + 1 : ℕ) : ℝ) ^ 2 *
          ‖createSector n h (exponentialSector g n)‖ ^ 2 := by ring
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 *
        (‖h‖ ^ 2 * (((n + 1 : ℕ) : ℝ) *
          ‖exponentialSector g n‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hc (sq_nonneg _)
    _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 *
        (‖h‖ ^ 2 * (((n + 1 : ℕ) : ℝ) *
          ((‖g‖ ^ 2) ^ n / (n.factorial : ℝ)))) := by
      gcongr
    _ = ‖h‖ ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 3 *
        ((‖g‖ ^ 2) ^ n / (n.factorial : ℝ))) := by ring

theorem creation_exponentialVector_mem_numberOperator (g h : Sector 1) :
    creation h ⟨exponentialVector g, exponentialVector_mem_creation g h⟩ ∈
      numberOperator.domain := by
  change Memℓp (fun n => numberSector n
    ((creation h ⟨exponentialVector g,
      exponentialVector_mem_creation g h⟩) n)) 2
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    summable_numberSector_creation_exponential_norm_sq g h

theorem creation_exponentialVector_mem_freeEnergy {CE : ℝ}
    (hCE : 0 ≤ CE) (g h : Sector 1) :
    creation h ⟨exponentialVector g, exponentialVector_mem_creation g h⟩ ∈
      (freeEnergy hCE).domain :=
  mem_freeEnergy_domain_of_mem_numberOperator_domain hCE _
    (creation_exponentialVector_mem_numberOperator g h)

theorem freeEnergy_exponentialVector_mem_freeEnergy {CE : ℝ}
    (hCE : 0 ≤ CE) (g : Sector 1) :
    freeEnergy hCE ⟨exponentialVector g,
      exponentialVector_mem_freeEnergy hCE g⟩ ∈ (freeEnergy hCE).domain := by
  rw [freeEnergy_exponentialVector hCE g]
  exact creation_exponentialVector_mem_freeEnergy hCE g (energy hCE 1 g)

end RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialSecondDomain
end
