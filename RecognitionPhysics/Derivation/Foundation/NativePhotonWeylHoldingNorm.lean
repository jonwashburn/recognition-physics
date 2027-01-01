import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylSourceConjugacy

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylHoldingNorm
open NativePhotonPhysicalField NativePhotonWeightedInsertion NativePhotonFockEnergyBounds
open NativePhotonAnnihilationEnergy
open NativePhotonFieldRelativeBound NativePhotonSourceHamiltonian NativePhotonWeylSourceConjugacy
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 200000

local instance : NormedSpace ℂ Carrier := inferInstance

theorem fullWeyl_free_norm_eq {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    ‖freeEnergy hCE ⟨fullWeyl z (ψ : Carrier),
        (fullWeyl_mem_freeEnergy_iff hCE z (ψ : Carrier)).mpr ψ.property⟩‖ =
      ‖hamiltonian hCE z 1 ψ‖ := by
  have h := congrArg (fun v : Carrier => ‖v‖) (hamiltonian_eq_weyl_freeEnergy hCE z ψ)
  simpa only [LinearIsometryEquiv.norm_map] using h.symm

theorem fullWeyl_free_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    ‖freeEnergy hCE ⟨fullWeyl z (ψ : Carrier),
        (fullWeyl_mem_freeEnergy_iff hCE z (ψ : Carrier)).mpr ψ.property⟩‖ ≤
      ‖freeEnergy hCE ψ‖ + ‖energy hCE 1 z‖ * ‖(ψ : Carrier)‖ +
        2 * (‖sqrtOnePhoton hCE z‖ * Real.sqrt (energyMoment hCE (ψ : Carrier))) +
        ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖(ψ : Carrier)‖ := by
  rw [fullWeyl_free_norm_eq, hamiltonian_apply]
  simp only [Complex.ofReal_one, one_smul, compensation, one_pow, one_mul]
  have hf := sourceFieldValue_norm_le hCE z (ψ : Carrier) (freeEnergy_hasFiniteEnergy hCE ψ)
  rw [← sourceFieldOnFree_apply] at hf
  have hn := norm_add_le (freeEnergy hCE ψ + sourceFieldOnFree hCE z ψ)
    (((‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) : ℂ) • (ψ : Carrier))
  have ha := norm_add_le (freeEnergy hCE ψ) (sourceFieldOnFree hCE z ψ)
  rw [norm_smul, Complex.norm_of_nonneg (sq_nonneg ‖sqrtOnePhoton hCE z‖)] at hn
  linarith

theorem fullWeyl_free_norm_le_affine {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) (δ : ℝ) (hδ : 0 < δ) :
    ‖freeEnergy hCE ⟨fullWeyl z (ψ : Carrier),
        (fullWeyl_mem_freeEnergy_iff hCE z (ψ : Carrier)).mpr ψ.property⟩‖ ≤
      (1 + δ) * ‖freeEnergy hCE ψ‖ +
        (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / δ +
          ‖sqrtOnePhoton hCE z‖ ^ 2) * ‖(ψ : Carrier)‖ := by
  rw [fullWeyl_free_norm_eq, hamiltonian_apply]
  simp only [Complex.ofReal_one, one_smul, compensation, one_pow, one_mul]
  have hf := sourceField_norm_le hCE z ψ δ hδ
  change ‖sourceFieldOnFree hCE z ψ‖ ≤ _ at hf
  have hn := norm_add_le (freeEnergy hCE ψ + sourceFieldOnFree hCE z ψ)
    (((‖sqrtOnePhoton hCE z‖ ^ 2 : ℝ) : ℂ) • (ψ : Carrier))
  have ha := norm_add_le (freeEnergy hCE ψ) (sourceFieldOnFree hCE z ψ)
  rw [norm_smul, Complex.norm_of_nonneg (sq_nonneg ‖sqrtOnePhoton hCE z‖)] at hn
  nlinarith

theorem fullWeyl_free_norm_le_twice {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    ‖freeEnergy hCE ⟨fullWeyl z (ψ : Carrier),
        (fullWeyl_mem_freeEnergy_iff hCE z (ψ : Carrier)).mpr ψ.property⟩‖ ≤
      2 * ‖freeEnergy hCE ψ‖ +
        (‖energy hCE 1 z‖ + 2 * ‖sqrtOnePhoton hCE z‖ ^ 2) * ‖(ψ : Carrier)‖ := by
  have h := fullWeyl_free_norm_le_affine hCE z ψ 1 zero_lt_one
  calc
    _ ≤ _ := h
    _ = _ := by ring

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylHoldingNorm
