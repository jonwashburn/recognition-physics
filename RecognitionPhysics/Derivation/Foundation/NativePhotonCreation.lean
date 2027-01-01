import RecognitionPhysics.Derivation.Foundation.NativePhotonTensorInsertion
import RecognitionPhysics.Derivation.Foundation.NativePhotonSymmetrization
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCreation

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonTransverseSector NativePhotonPolarizationTensor
open NativePhotonTensorInsertion NativePhotonSymmetrization
open scoped BigOperators ENNReal

noncomputable section

theorem divergence_insert_zero (n : ℕ) (p : Fin (n + 1) → Fin 3)
    (k : Fin (n + 1) → Momentum) (u : Polarization 1) (v : Polarization n) :
    divergenceValue (n + 1) 0 p k (polarizationInsert n u v) =
      divergenceValue 1 0 (fun _ => p 0) (fun _ => k 0) u * v (fun i => p i.succ) := by
  unfold divergenceValue
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  have ht : (fun i : Fin n => Function.update p 0 a i.succ) = (fun i => p i.succ) :=
    Fin.tail_update_zero p a
  have hu : Function.update (fun _ : Fin 1 => p 0) 0 a = (fun _ => a) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  simp only [polarizationInsert_apply, ht, hu, cubicRow]
  simp [mul_assoc]

theorem divergence_insert_succ (n : ℕ) (j : Fin n) (p : Fin (n + 1) → Fin 3)
    (k : Fin (n + 1) → Momentum) (u : Polarization 1) (v : Polarization n) :
    divergenceValue (n + 1) j.succ p k (polarizationInsert n u v) =
      u (fun _ => p 0) * divergenceValue n j (fun i => p i.succ) (fun i => k i.succ) v := by
  unfold divergenceValue
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have ht : (fun i : Fin n => Function.update p j.succ a i.succ) =
      Function.update (fun i => p i.succ) j a := Fin.tail_update_succ p j a
  have hh : Function.update p j.succ a 0 = p 0 :=
    Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j)) a p
  simp only [polarizationInsert_apply, ht, hh, cubicRow]
  ring

theorem insert_mem_transverse (n : ℕ) (g : RawSector 1) (f : RawSector n)
    (hg : g ∈ transverseSubmodule 1) (hf : f ∈ transverseSubmodule n) :
    insert n g f ∈ transverseSubmodule (n + 1) := by
  have hh : MeasurePreserving (fun k : Fin (n + 1) → Momentum => fun _ : Fin 1 => k 0)
      (sectorMeasure (n + 1)) (sectorMeasure 1) :=
    oneMomentum_preserves.symm.comp (measurePreserving_fst.comp (headTail_preserves n))
  have ht : MeasurePreserving (fun k : Fin (n + 1) → Momentum => fun i => k i.succ)
      (sectorMeasure (n + 1)) (sectorMeasure n) :=
    measurePreserving_snd.comp (headTail_preserves n)
  have hg' := hh.quasiMeasurePreserving.ae ((mem_transverseSubmodule_iff_ae 1 g).mp hg)
  have hf' := ht.quasiMeasurePreserving.ae ((mem_transverseSubmodule_iff_ae n f).mp hf)
  apply (mem_transverseSubmodule_iff_ae (n + 1) _).mpr
  filter_upwards [insert_ae n g f, hg', hf'] with k hi hgk hfk
  intro j p
  rw [hi]
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [divergence_insert_zero, hgk 0 (fun _ => p 0), zero_mul]
  · rw [divergence_insert_succ, hfk i (fun l => p l.succ), mul_zero]

def physicalInsert (n : ℕ) (g : NativePhotonPhysicalField.Sector 1) :
    NativePhotonPhysicalField.Sector n →L[ℂ] NativePhotonPhysicalField.Sector (n + 1) :=
  (((symmetrizer (n + 1)).comp (insertCLM n (g : RawSector 1))).comp
    (NativePhotonPhysicalField.physicalSubmodule n).subtypeL).codRestrict
      (NativePhotonPhysicalField.physicalSubmodule (n + 1))
      (fun f => symmetrizer_mem_physical (n + 1) _
        (insert_mem_transverse n g f g.property.2 f.property.2))

theorem physicalInsert_coe (n : ℕ) (g : NativePhotonPhysicalField.Sector 1)
    (f : NativePhotonPhysicalField.Sector n) :
    (physicalInsert n g f : RawSector (n + 1)) = symmetrizer (n + 1) (insert n g f) := rfl

theorem physicalInsert_norm_le (n : ℕ) (g : NativePhotonPhysicalField.Sector 1)
    (f : NativePhotonPhysicalField.Sector n) : ‖physicalInsert n g f‖ ≤ ‖g‖ * ‖f‖ := by
  change ‖symmetrizer (n + 1) (insert n g f)‖ ≤ ‖g‖ * ‖f‖
  exact (symmetrizer_norm_le _ _).trans_eq (insert_norm n g f)

def createSector (n : ℕ) (g : NativePhotonPhysicalField.Sector 1) :
    NativePhotonPhysicalField.Sector n →L[ℂ] NativePhotonPhysicalField.Sector (n + 1) :=
  (Real.sqrt (n + 1) : ℂ) • physicalInsert n g

theorem createSector_norm_le (n : ℕ) (g : NativePhotonPhysicalField.Sector 1)
    (f : NativePhotonPhysicalField.Sector n) :
    ‖createSector n g f‖ ≤ Real.sqrt (n + 1) * ‖g‖ * ‖f‖ := by
  change ‖(Real.sqrt (n + 1) : ℂ) • physicalInsert n g f‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (physicalInsert_norm_le n g f)
    (Real.sqrt_nonneg _)).trans_eq (mul_assoc _ _ _).symm

def annihilateSector (n : ℕ) (g : NativePhotonPhysicalField.Sector 1) :
    NativePhotonPhysicalField.Sector (n + 1) →L[ℂ] NativePhotonPhysicalField.Sector n :=
  (createSector n g).adjoint

theorem annihilateSector_adjoint (n : ℕ) (g : NativePhotonPhysicalField.Sector 1)
    (u : NativePhotonPhysicalField.Sector n) (v : NativePhotonPhysicalField.Sector (n + 1)) :
    inner ℂ (createSector n g u) v = inner ℂ u (annihilateSector n g v) := by
  exact ((createSector n g).adjoint_inner_right u v).symm

theorem createSector_opNorm_le (n : ℕ) (g : NativePhotonPhysicalField.Sector 1) :
    ‖createSector n g‖ ≤ Real.sqrt (n + 1) * ‖g‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  intro f
  exact createSector_norm_le n g f

theorem annihilateSector_norm_le (n : ℕ) (g : NativePhotonPhysicalField.Sector 1)
    (f : NativePhotonPhysicalField.Sector (n + 1)) :
    ‖annihilateSector n g f‖ ≤ Real.sqrt (n + 1) * ‖g‖ * ‖f‖ := by
  have ha : ‖annihilateSector n g‖ = ‖createSector n g‖ :=
    ContinuousLinearMap.adjoint.norm_map _
  calc
    ‖annihilateSector n g f‖ ≤ ‖annihilateSector n g‖ * ‖f‖ :=
      (annihilateSector n g).le_opNorm f
    _ = ‖createSector n g‖ * ‖f‖ := by rw [ha]
    _ ≤ Real.sqrt (n + 1) * ‖g‖ * ‖f‖ :=
      mul_le_mul_of_nonneg_right (createSector_opNorm_le n g) (norm_nonneg _)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCreation
