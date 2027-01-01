import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSpanEnergy
import RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationEnergy

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSpanEnergyBound

open NativePhotonPhysicalField NativePhotonFockOperators
open NativePhotonWeightedInsertion NativePhotonAnnihilationEnergy
open NativePhotonFiniteSpanEnergy
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped InnerProductSpace

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem source_annihilation_norm_le_sqrt_energy {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ)
    (hd : ψ ∈ (annihilation (energy hCE 1 z)).domain) :
    ‖annihilation (energy hCE 1 z) ⟨ψ, hd⟩‖ ≤
      ‖sqrtOnePhoton hCE z‖ * Real.sqrt (energyMoment hCE ψ) := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (energyMoment_nonneg hCE ψ)]
  exact source_annihilation_norm_sq_le_energy hCE z ψ hψ

theorem source_annihilation_cross_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : HasFiniteEnergy hCE ψ)
    (hd : ψ ∈ (annihilation (energy hCE 1 z)).domain) :
    (inner ℂ ψ (annihilation (energy hCE 1 z) ⟨ψ, hd⟩)).re ≤
      ‖ψ‖ * (‖sqrtOnePhoton hCE z‖ * Real.sqrt (energyMoment hCE ψ)) := by
  exact (re_inner_le_norm (𝕜 := ℂ) ψ
    (annihilation (energy hCE 1 z) ⟨ψ, hd⟩)).trans
      (mul_le_mul_of_nonneg_left
        (source_annihilation_norm_le_sqrt_energy hCE z ψ hψ hd) (norm_nonneg ψ))

theorem fullWeyl_exponentialSpan_energy_le_sq {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : exponentialSpan) :
    energyMoment hCE (fullWeyl z (ψ : Carrier)) ≤
      (Real.sqrt (energyMoment hCE (ψ : Carrier)) +
        ‖sqrtOnePhoton hCE z‖ * ‖(ψ : Carrier)‖) ^ 2 := by
  have hfinite : HasFiniteEnergy hCE (ψ : Carrier) :=
    freeEnergy_hasFiniteEnergy hCE
      ⟨(ψ : Carrier), exponentialSpan_mem_freeEnergy hCE ψ⟩
  obtain ⟨hd, hshift⟩ := fullWeyl_exponentialSpan_energy_shift hCE z ψ
  have hcross := source_annihilation_cross_le hCE z (ψ : Carrier) hfinite hd
  rw [hshift]
  have hroot := Real.sq_sqrt (energyMoment_nonneg hCE (ψ : Carrier))
  nlinarith only [hcross, hroot]

theorem fullWeyl_exponentialSpan_sqrt_energy_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : exponentialSpan) :
    Real.sqrt (energyMoment hCE (fullWeyl z (ψ : Carrier))) ≤
      Real.sqrt (energyMoment hCE (ψ : Carrier)) +
        ‖sqrtOnePhoton hCE z‖ * ‖(ψ : Carrier)‖ := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨add_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    fullWeyl_exponentialSpan_energy_le_sq hCE z ψ⟩

theorem fullWeyl_synthesis_sqrt_energy_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (a : Coefficients) :
    Real.sqrt (energyMoment hCE (fullWeyl z (synthesis a))) ≤
      Real.sqrt (energyMoment hCE (synthesis a)) +
        ‖sqrtOnePhoton hCE z‖ * ‖synthesis a‖ := by
  exact fullWeyl_exponentialSpan_sqrt_energy_le hCE z
    ⟨synthesis a, ⟨a, rfl⟩⟩

theorem fullWeyl_exponentialSpan_hasFiniteEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : exponentialSpan) :
    HasFiniteEnergy hCE (fullWeyl z (ψ : Carrier)) :=
  freeEnergy_hasFiniteEnergy hCE
    ⟨fullWeyl z (ψ : Carrier), fullWeyl_exponentialSpan_mem_freeEnergy hCE z ψ⟩

end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSpanEnergyBound

end
