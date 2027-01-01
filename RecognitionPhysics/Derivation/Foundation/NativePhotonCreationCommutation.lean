import RecognitionPhysics.Derivation.Foundation.NativePhotonMixedSwap
import RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionEnergy
import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialVector

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCreationCommutation

open NativePhotonFreeField NativePhotonPhysicalField
open NativePhotonBosonicSector (permutation permutation_mul permutation_sectorOperator)
open NativePhotonSymmetrization
open NativePhotonTensorInsertion NativePhotonInsertionCosets
open NativePhotonMixedSwap NativePhotonInsertionEnergy
open NativePhotonCreation NativePhotonCreationVacuum
open NativePhotonPhysicalVacuum NativePhotonExponentialVector
open NativePhotonFockOperators
open scoped BigOperators
noncomputable section

theorem symmetrizer_permutation (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : RawSector n) :
    symmetrizer n (permutation n σ f) = symmetrizer n f := by
  classical
  simp only [symmetrizer_apply, permutation_mul]
  congr 1
  simpa only [Equiv.coe_mulRight] using Equiv.sum_comp (Equiv.mulRight σ)
    (fun τ : Equiv.Perm (Fin n) => permutation n τ f)

theorem symmetrizer_insert_symmetrizer (n : ℕ) (g : RawSector 1) (f : RawSector n) :
    symmetrizer (n + 1) (insert n g (symmetrizer n f)) =
      symmetrizer (n + 1) (insert n g f) := by
  classical
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm (Fin n)))
  have hterm (σ : Equiv.Perm (Fin n)) :
      symmetrizer (n + 1) (insert n g (permutation n σ f)) =
        symmetrizer (n + 1) (insert n g f) := by
    rw [← tailPermutation_insert, symmetrizer_permutation]
  calc
    symmetrizer (n + 1) (insert n g (symmetrizer n f)) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n), symmetrizer (n + 1) (insert n g (permutation n σ f)) := by
      change symmetrizer (n + 1) ((insertCLM n g) (symmetrizer n f)) = _
      rw [symmetrizer_apply n f]
      simp only [map_smul, map_sum, insertCLM_apply]
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ •
        ((Fintype.card (Equiv.Perm (Fin n)) : ℂ) •
          symmetrizer (n + 1) (insert n g f)) := by
      simp only [hterm, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    _ = symmetrizer (n + 1) (insert n g f) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

theorem symmetrized_double_insert_commute (n : ℕ) (g h : RawSector 1) (f : RawSector n) :
    symmetrizer (n + 2) (insert (n + 1) g (symmetrizer (n + 1) (insert n h f))) =
      symmetrizer (n + 2) (insert (n + 1) h (symmetrizer (n + 1) (insert n g f))) := by
  rw [symmetrizer_insert_symmetrizer, symmetrizer_insert_symmetrizer]
  rw [← swap_insert_insert n g h f, symmetrizer_permutation]

theorem physicalInsert_commute (n : ℕ) (g h : Sector 1) (f : Sector n) :
    physicalInsert (n + 1) g (physicalInsert n h f) =
      physicalInsert (n + 1) h (physicalInsert n g f) := by
  apply Subtype.ext
  change symmetrizer (n + 2) (insert (n + 1) g (symmetrizer (n + 1) (insert n h f))) =
    symmetrizer (n + 2) (insert (n + 1) h (symmetrizer (n + 1) (insert n g f)))
  exact symmetrized_double_insert_commute n g h f

theorem createSector_commute (n : ℕ) (g h : Sector 1) (f : Sector n) :
    createSector (n + 1) g (createSector n h f) =
      createSector (n + 1) h (createSector n g f) := by
  change (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) • physicalInsert (n + 1) g
      ((Real.sqrt (n + 1) : ℂ) • physicalInsert n h f) =
    (Real.sqrt ((n + 1 : ℕ) + 1) : ℂ) • physicalInsert (n + 1) h
      ((Real.sqrt (n + 1) : ℂ) • physicalInsert n g f)
  rw [map_smul, map_smul, physicalInsert_commute n g h f]

theorem createSector_comp_commute (n : ℕ) (g h : Sector 1) :
    (createSector (n + 1) g).comp (createSector n h) =
      (createSector (n + 1) h).comp (createSector n g) := by
  apply ContinuousLinearMap.ext
  intro f
  exact createSector_commute n g h f

theorem sectorOperator_symmetrizer {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : RawSector n) :
    sectorOperator hCE n (symmetrizer n f) = symmetrizer n (sectorOperator hCE n f) := by
  classical
  simp only [symmetrizer_apply, map_smul, map_sum, ← permutation_sectorOperator]

theorem energy_physicalInsert {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (g : Sector 1) (f : Sector n) :
    energy hCE (n + 1) (physicalInsert n g f) =
      physicalInsert n (energy hCE 1 g) f + physicalInsert n g (energy hCE n f) := by
  apply Subtype.ext
  change sectorOperator hCE (n + 1) (symmetrizer (n + 1) (insert n g f)) =
    symmetrizer (n + 1) (insert n (sectorOperator hCE 1 (g : RawSector 1)) f) +
    symmetrizer (n + 1) (insert n g (sectorOperator hCE n (f : RawSector n)))
  rw [sectorOperator_symmetrizer, sectorOperator_insert, map_add]

theorem energy_createSector {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (g : Sector 1) (f : Sector n) :
    energy hCE (n + 1) (createSector n g f) =
      createSector n (energy hCE 1 g) f + createSector n g (energy hCE n f) := by
  change energy hCE (n + 1) ((Real.sqrt (n + 1) : ℂ) • physicalInsert n g f) =
    (Real.sqrt (n + 1) : ℂ) • physicalInsert n (energy hCE 1 g) f +
    (Real.sqrt (n + 1) : ℂ) • physicalInsert n g (energy hCE n f)
  rw [map_smul, energy_physicalInsert, smul_add]

theorem energy_comp_createSector {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (g : Sector 1) :
    (energy hCE (n + 1)).comp (createSector n g) =
      createSector n (energy hCE 1 g) + (createSector n g).comp (energy hCE n) := by
  apply ContinuousLinearMap.ext
  intro f
  exact energy_createSector hCE n g f

theorem energy_exponentialSector_succ {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) (n : ℕ) :
    energy hCE (n + 1) (exponentialSector g (n + 1)) =
      createSector n (energy hCE 1 g) (exponentialSector g n) := by
  induction n with
  | zero => rw [exponentialSector_one, exponentialSector_zero, createSector_vacuum]
  | succ n ih =>
      have h₁ : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have h₂ : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
      have hs : (1 / ((n + 1 + 1 : ℕ) : ℂ)) * (1 / ((n + 1 : ℕ) : ℂ)) +
          1 / ((n + 1 + 1 : ℕ) : ℂ) = 1 / ((n + 1 : ℕ) : ℂ) := by
        push_cast at h₁ h₂ ⊢
        field_simp [h₁, h₂] <;> ring
      rw [exponentialSector_succ g (n + 1), map_smul, energy_createSector, ih,
        createSector_commute n g (energy hCE 1 g) (exponentialSector g n),
        exponentialSector_succ g n]
      simp only [map_smul]
      rw [smul_add, smul_smul, ← add_smul, hs]

theorem freeEnergy_exponentialVector {CE : ℝ} (hCE : 0 ≤ CE) (g : Sector 1) :
    freeEnergy hCE ⟨exponentialVector g, exponentialVector_mem_freeEnergy hCE g⟩ =
      creation (energy hCE 1 g)
        ⟨exponentialVector g, exponentialVector_mem_creation g (energy hCE 1 g)⟩ := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
      simp only [freeEnergy_apply, creation_apply_zero, exponentialVector_apply]
      exact energy_zero hCE _
  | succ n =>
      simp only [freeEnergy_apply, creation_apply_succ, exponentialVector_apply]
      exact energy_exponentialSector_succ hCE g n

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCreationCommutation
