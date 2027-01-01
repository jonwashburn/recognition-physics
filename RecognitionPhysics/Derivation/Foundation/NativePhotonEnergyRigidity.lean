import RecognitionPhysics.Derivation.Foundation.NativePhotonCoordinateEnergy
import Mathlib.Topology.Instances.ENNReal.Lemmas

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyRigidity

open NativePhotonFreeField NativePhotonCoordinateEnergy
open scoped BigOperators ENNReal

noncomputable section

theorem raw_energy_eq_zero_iff {CE : ℝ} (hCE : 0 < CE) (n : ℕ)
    (f : RawSector (n + 1)) :
    (inner ℂ f (sectorOperator hCE.le (n + 1) f)).re = 0 ↔ f = 0 := by
  constructor
  · intro hf
    have hs : (∑ j : Fin (n + 1),
        ‖sqrtCoordinateEnergy hCE.le (n + 1) j f‖ ^ 2) = 0 :=
      (sum_sqrtCoordinateEnergy_norm_sq hCE.le (n + 1) f).trans hf
    have hz : ∀ j : Fin (n + 1), sqrtCoordinateEnergy hCE.le (n + 1) j f = 0 := by
      intro j
      have hsq : ‖sqrtCoordinateEnergy hCE.le (n + 1) j f‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hs j
          (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have he : sectorOperator hCE.le (n + 1) f = 0 := by
      rw [← sum_coordinateEnergy_apply]
      apply Finset.sum_eq_zero
      intro j _
      rw [← sqrtCoordinateEnergy_square, hz j, map_zero]
    apply sectorOperator_succ_injective hCE n
    simpa only [map_zero] using he
  · intro hf
    subst f
    simp

theorem physical_energy_eq_zero_iff {CE : ℝ} (hCE : 0 < CE) (n : ℕ)
    (f : NativePhotonPhysicalField.Sector (n + 1)) :
    (inner ℂ f (NativePhotonPhysicalField.energy hCE.le (n + 1) f)).re = 0 ↔
      f = 0 := by
  change (inner ℂ (f : RawSector (n + 1))
    (sectorOperator hCE.le (n + 1) (f : RawSector (n + 1)))).re = 0 ↔ f = 0
  rw [raw_energy_eq_zero_iff hCE n]
  constructor
  · intro h
    exact Subtype.ext h
  · intro h
    subst f
    rfl

theorem physical_energy_pos {CE : ℝ} (hCE : 0 < CE) (n : ℕ)
    (f : NativePhotonPhysicalField.Sector (n + 1)) (hf : f ≠ 0) :
    0 < (inner ℂ f (NativePhotonPhysicalField.energy hCE.le (n + 1) f)).re := by
  exact lt_of_le_of_ne (NativePhotonPhysicalField.energy_nonneg hCE.le (n + 1) f)
    (Ne.symm (fun h => hf ((physical_energy_eq_zero_iff hCE n f).mp h)))

def positiveSectorForm {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : NativePhotonPhysicalField.Carrier) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal
    (inner ℂ (ψ (n + 1)) (NativePhotonPhysicalField.energy hCE (n + 1)
      (ψ (n + 1)))).re

theorem positiveSectorForm_eq_zero_iff {CE : ℝ} (hCE : 0 < CE)
    (ψ : NativePhotonPhysicalField.Carrier) :
    positiveSectorForm hCE.le ψ = 0 ↔ ∀ n : ℕ, ψ (n + 1) = 0 := by
  unfold positiveSectorForm
  rw [ENNReal.tsum_eq_zero]
  constructor
  · intro h n
    apply (physical_energy_eq_zero_iff hCE n (ψ (n + 1))).mp
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp (h n))
      (NativePhotonPhysicalField.energy_nonneg hCE.le (n + 1) (ψ (n + 1)))
  · intro h n
    rw [(physical_energy_eq_zero_iff hCE n (ψ (n + 1))).mpr (h n)]
    exact ENNReal.ofReal_zero

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonEnergyRigidity
