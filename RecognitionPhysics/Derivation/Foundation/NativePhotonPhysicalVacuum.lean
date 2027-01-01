import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField
import RecognitionPhysics.Derivation.Foundation.NativePhotonVacuum

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum

open NativePhotonPhysicalField NativePhotonFreeField
open scoped ENNReal

noncomputable section

theorem physicalSubmodule_zero : physicalSubmodule 0 = ⊤ := by
  ext f
  constructor
  · intro _
    trivial
  · intro _
    constructor
    · intro σ
      have hσ : σ = 1 := Subsingleton.elim _ _
      rw [hσ, NativePhotonBosonicSector.permutation_one]
    · rw [NativePhotonTransverseSector.transverseSubmodule_zero]
      trivial

def vacuumSector : Sector 0 :=
  ⟨NativePhotonVacuum.vacuumSector, by rw [physicalSubmodule_zero]; trivial⟩

theorem vacuumSector_norm : ‖vacuumSector‖ = 1 :=
  NativePhotonVacuum.vacuumSector_norm

theorem zeroSector_eq_smul (f : Sector 0) : ∃ c : ℂ, f = c • vacuumSector := by
  obtain ⟨c, hc⟩ := NativePhotonVacuum.zeroSector_eq_smul (f : RawSector 0)
  exact ⟨c, Subtype.ext hc⟩

theorem energy_zero {CE : ℝ} (hCE : 0 ≤ CE) (f : Sector 0) :
    energy hCE 0 f = 0 :=
  Subtype.ext (NativePhotonVacuum.sectorOperator_zero hCE (f : RawSector 0))

def vacuum : Carrier := lp.single 2 0 vacuumSector

theorem vacuum_zero : vacuum 0 = vacuumSector := lp.single_apply_self 2 0 vacuumSector

theorem vacuum_succ (n : ℕ) : vacuum (n + 1) = 0 :=
  lp.single_apply_ne 2 0 vacuumSector (Nat.succ_ne_zero n)

theorem vacuum_norm : ‖vacuum‖ = 1 := by
  rw [vacuum, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact vacuumSector_norm

theorem vacuum_mem_domain {CE : ℝ} (hCE : 0 ≤ CE) :
    vacuum ∈ (freeEnergy hCE).domain :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.single_mem_maximalDomain (energy hCE) 0 vacuumSector

def domainVacuum {CE : ℝ} (hCE : 0 ≤ CE) : (freeEnergy hCE).domain :=
  ⟨vacuum, vacuum_mem_domain hCE⟩

theorem freeEnergy_vacuum {CE : ℝ} (hCE : 0 ≤ CE) :
    freeEnergy hCE (domainVacuum hCE) = 0 := by
  change RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator (energy hCE)
    ⟨lp.single 2 0 vacuumSector, _⟩ = 0
  rw [RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_single, energy_zero]
  exact lp.single_zero 2 0

theorem freeEnergy_eq_zero_of_eq_smul {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) (c : ℂ)
    (hψ : (ψ : Carrier) = c • vacuum) : freeEnergy hCE ψ = 0 := by
  apply lp.ext
  funext n
  change energy hCE n ((ψ : Carrier) n) = 0
  rw [hψ]
  cases n with
  | zero => exact energy_zero hCE _
  | succ n =>
      simp only [lp.coeFn_smul, Pi.smul_apply, vacuum_succ, smul_zero, map_zero]

theorem freeEnergy_kernel_iff {CE : ℝ} (hCE : 0 < CE)
    (ψ : (freeEnergy hCE.le).domain) :
    freeEnergy hCE.le ψ = 0 ↔ ∃ c : ℂ, (ψ : Carrier) = c • vacuum := by
  constructor
  · intro hψ
    obtain ⟨c, hc⟩ := zeroSector_eq_smul ((ψ : Carrier) 0)
    refine ⟨c, ?_⟩
    apply lp.ext
    funext n
    cases n with
    | zero => simpa only [lp.coeFn_smul, Pi.smul_apply, vacuum_zero] using hc
    | succ n =>
        rw [freeEnergy_kernel_succ hCE ψ hψ n]
        simp only [lp.coeFn_smul, Pi.smul_apply, vacuum_succ, smul_zero]
  · rintro ⟨c, hc⟩
    exact freeEnergy_eq_zero_of_eq_smul hCE.le ψ c hc

theorem normalized_kernel_eq_smul {CE : ℝ} (hCE : 0 < CE)
    (ψ : (freeEnergy hCE.le).domain) (hψ : freeEnergy hCE.le ψ = 0)
    (hnorm : ‖(ψ : Carrier)‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (ψ : Carrier) = c • vacuum := by
  obtain ⟨c, hc⟩ := (freeEnergy_kernel_iff hCE ψ).mp hψ
  refine ⟨c, ?_, hc⟩
  rw [hc, norm_smul, vacuum_norm, mul_one] at hnorm
  exact hnorm

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum
