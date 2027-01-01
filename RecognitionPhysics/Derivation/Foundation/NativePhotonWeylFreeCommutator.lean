import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylHoldingNorm

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylFreeCommutator

open NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonFockEnergyBounds NativePhotonAnnihilationEnergy
open NativePhotonFieldRelativeBound NativePhotonSourceHamiltonian
open NativePhotonWeylSourceConjugacy
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000

local instance : NormedSpace ℂ Carrier := inferInstance

def freeCommutator {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (ψ : (freeEnergy hCE).domain) : Carrier :=
  freeEnergy hCE ⟨fullWeyl z (ψ : Carrier),
    (fullWeyl_mem_freeEnergy_iff hCE z (ψ : Carrier)).mpr ψ.property⟩ -
    fullWeyl z (freeEnergy hCE ψ)

theorem freeCommutator_eq {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    freeCommutator hCE z ψ = fullWeyl z
      (sourceFieldOnFree hCE z ψ +
        (((‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) : ℂ) • (ψ : Carrier))) := by
  have h := congrArg (fullWeyl z) (hamiltonian_eq_weyl_freeEnergy hCE z ψ)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  unfold freeCommutator
  rw [← h, ← map_sub, hamiltonian_apply]
  simp only [Complex.ofReal_one, one_smul, compensation, one_pow, one_mul]
  congr 1
  abel

theorem freeCommutator_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    ‖freeCommutator hCE z ψ‖ ≤
      ‖energy hCE 1 z‖ * ‖(ψ : Carrier)‖ +
        2 * (‖sqrtOnePhoton hCE z‖ * Real.sqrt (energyMoment hCE (ψ : Carrier))) +
        ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖(ψ : Carrier)‖ := by
  rw [freeCommutator_eq, LinearIsometryEquiv.norm_map]
  have hf := sourceFieldValue_norm_le hCE z (ψ : Carrier)
    (freeEnergy_hasFiniteEnergy hCE ψ)
  rw [← sourceFieldOnFree_apply] at hf
  have hn := norm_add_le (sourceFieldOnFree hCE z ψ)
    (((‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) : ℂ) • (ψ : Carrier))
  rw [norm_smul, Complex.norm_of_nonneg (sq_nonneg ‖sqrtOnePhoton hCE z‖)] at hn
  linarith

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylFreeCommutator
