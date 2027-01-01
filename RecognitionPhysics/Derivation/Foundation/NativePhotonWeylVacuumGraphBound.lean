import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylSourceConjugacy
import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylVacuumGraphBound

open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonWeightedInsertion NativePhotonFieldRelativeBound
open NativePhotonSourceHamiltonian NativePhotonWeylSourceConjugacy
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality

local instance : NormedSpace ℂ Carrier := inferInstance

theorem fullWeyl_vacuum_free_norm_le {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    ‖freeEnergy hCE ⟨fullWeyl z vacuum,
        (fullWeyl_mem_freeEnergy_iff hCE z vacuum).mpr (vacuum_mem_domain hCE)⟩‖ ≤
      ‖energy hCE 1 z‖ + 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 := by
  have he := congrArg (fun v : Carrier => ‖v‖)
    (hamiltonian_eq_weyl_freeEnergy hCE z (domainVacuum hCE))
  simp only [LinearIsometryEquiv.norm_map] at he
  change ‖hamiltonian hCE z 1 (domainVacuum hCE)‖ =
    ‖freeEnergy hCE ⟨fullWeyl z vacuum,
      (fullWeyl_mem_freeEnergy_iff hCE z vacuum).mpr (vacuum_mem_domain hCE)⟩‖ at he
  rw [← he, hamiltonian_apply]
  simp only [Complex.ofReal_one, one_smul, compensation, one_pow, one_mul,
    freeEnergy_vacuum, zero_add]
  have hf := sourceField_norm_le hCE z (domainVacuum hCE) 1 zero_lt_one
  change ‖sourceFieldOnFree hCE z (domainVacuum hCE)‖ ≤ _ at hf
  simp only [freeEnergy_vacuum, norm_zero, mul_zero, zero_add, div_one] at hf
  have hv : (domainVacuum hCE : Carrier) = vacuum := rfl
  simp only [hv, vacuum_norm, mul_one] at hf ⊢
  have ht := norm_add_le (sourceFieldOnFree hCE z (domainVacuum hCE))
    (((‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) : ℂ) • vacuum)
  rw [norm_smul, Complex.norm_of_nonneg (sq_nonneg _), vacuum_norm, mul_one] at ht
  linarith only [hf, ht]

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylVacuumGraphBound
