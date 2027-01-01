import RecognitionPhysics.Derivation.Foundation.NativePhotonBosonicSector
import RecognitionPhysics.Derivation.Foundation.NativePhotonTransverseSector

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open scoped ENNReal

noncomputable section

def physicalSubmodule (n : ℕ) : Submodule ℂ (RawSector n) :=
  NativePhotonBosonicSector.symmetricSubmodule n ⊓
    NativePhotonTransverseSector.transverseSubmodule n

theorem mem_physicalSubmodule (n : ℕ) (f : RawSector n) :
    f ∈ physicalSubmodule n ↔
      (∀ σ : Equiv.Perm (Fin n), NativePhotonBosonicSector.permutation n σ f = f) ∧
      (∀ᵐ k ∂sectorMeasure n, ∀ (j : Fin n) (p : Fin n → Fin 3),
        NativePhotonTransverseSector.divergenceValue n j p k (f k) = 0) := by
  change (f ∈ NativePhotonBosonicSector.symmetricSubmodule n ∧
    f ∈ NativePhotonTransverseSector.transverseSubmodule n) ↔ _
  rw [NativePhotonBosonicSector.mem_symmetricSubmodule,
    NativePhotonTransverseSector.mem_transverseSubmodule_iff_ae]

theorem physicalSubmodule_isClosed (n : ℕ) :
    IsClosed (physicalSubmodule n : Set (RawSector n)) :=
  (NativePhotonBosonicSector.symmetricSubmodule_isClosed n).inter
    (NativePhotonTransverseSector.transverseSubmodule_isClosed n)

abbrev Sector (n : ℕ) : Type := physicalSubmodule n

instance sectorCompleteSpace (n : ℕ) : CompleteSpace (Sector n) :=
  (physicalSubmodule_isClosed n).completeSpace_coe

theorem sectorOperator_mem {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (f : RawSector n) (hf : f ∈ physicalSubmodule n) :
    sectorOperator hCE n f ∈ physicalSubmodule n :=
  ⟨NativePhotonBosonicSector.sectorOperator_mem hCE n f hf.1,
    NativePhotonTransverseSector.sectorOperator_mem hCE n f hf.2⟩

def energy {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) : Sector n →L[ℂ] Sector n :=
  ((sectorOperator hCE n).comp (physicalSubmodule n).subtypeL).codRestrict
    (physicalSubmodule n) (fun f => sectorOperator_mem hCE n f f.property)

theorem energy_coe {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    (energy hCE n f : RawSector n) = sectorOperator hCE n f := rfl

theorem energy_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    (energy hCE n f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (sectorEnergy CE n k : ℂ) • (f : RawSector n) k :=
  sectorOperator_ae hCE n f

theorem energy_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    IsSelfAdjoint (energy hCE n) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (sectorOperator hCE n (f : RawSector n)) (g : RawSector n) =
    inner ℂ (f : RawSector n) (sectorOperator hCE n (g : RawSector n))
  exact (sectorOperator_isSelfAdjoint hCE n).isSymmetric
    (f : RawSector n) (g : RawSector n)

theorem energy_nonneg {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    0 ≤ (inner ℂ f (energy hCE n f)).re :=
  sectorOperator_nonneg hCE n (f : RawSector n)

theorem energy_succ_injective {CE : ℝ} (hCE : 0 < CE) (n : ℕ) :
    Function.Injective (energy hCE.le (n + 1)) := by
  intro f g hfg
  apply Subtype.ext
  apply sectorOperator_succ_injective hCE n
  exact congrArg (fun v : Sector (n + 1) => (v : RawSector (n + 1))) hfg

abbrev Carrier : Type := lp Sector 2

def freeEnergy {CE : ℝ} (hCE : 0 ≤ CE) : Carrier →ₗ.[ℂ] Carrier :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator (energy hCE)

theorem freeEnergy_domain {CE : ℝ} (hCE : 0 ≤ CE) (ψ : Carrier) :
    ψ ∈ (freeEnergy hCE).domain ↔
      Memℓp (fun n => energy hCE n (ψ n)) 2 := Iff.rfl

theorem freeEnergy_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) (n : ℕ) :
    freeEnergy hCE ψ n = energy hCE n ((ψ : Carrier) n) := rfl

theorem freeEnergy_ae {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) (n : ℕ) :
    (freeEnergy hCE ψ n : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (sectorEnergy CE n k : ℂ) • (((ψ : Carrier) n : RawSector n) k) :=
  energy_ae hCE n ((ψ : Carrier) n)

theorem freeEnergy_denseDomain {CE : ℝ} (hCE : 0 ≤ CE) :
    Dense ((freeEnergy hCE).domain : Set Carrier) :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_denseDomain _

theorem freeEnergy_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE) :
    IsSelfAdjoint (freeEnergy hCE) :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isSelfAdjoint _ (energy_isSelfAdjoint hCE)

theorem freeEnergy_isClosed {CE : ℝ} (hCE : 0 ≤ CE) :
    (freeEnergy hCE).IsClosed :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isClosed _ (energy_isSelfAdjoint hCE)

theorem freeEnergy_nonneg {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) :
    0 ≤ (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_nonneg _ (energy_nonneg hCE) ψ

theorem freeEnergy_kernel_succ {CE : ℝ} (hCE : 0 < CE)
    (ψ : (freeEnergy hCE.le).domain) (hψ : freeEnergy hCE.le ψ = 0) (n : ℕ) :
    (ψ : Carrier) (n + 1) = 0 := by
  apply energy_succ_injective hCE n
  have he := congrArg (fun f : Carrier => f (n + 1)) hψ
  simpa only [freeEnergy_apply, lp.coeFn_zero, Pi.zero_apply, map_zero] using he

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField
