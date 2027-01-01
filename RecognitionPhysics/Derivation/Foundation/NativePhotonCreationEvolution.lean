import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalEvolutionPhase
import RecognitionPhysics.Derivation.Foundation.NativePhotonCreation

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCreationEvolution

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonPhysicalField NativePhotonPhysicalEvolution
open NativePhotonTensorInsertion NativePhotonPolarizationTensor
open NativePhotonBosonicSector NativePhotonSymmetrization NativePhotonCreation
open scoped BigOperators

noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000

def sectorPhase (CE : ℝ) (n : ℕ) (t : ℝ) (k : Fin n → Momentum) : ℂ :=
  Complex.exp (Complex.I * (-(t * sectorEnergy CE n k) : ℝ))

theorem sectorPhase_permute (CE : ℝ) (n : ℕ) (t : ℝ)
    (k : Fin n → Momentum) (σ : Equiv.Perm (Fin n)) :
    sectorPhase CE n t (k ∘ σ) = sectorPhase CE n t k := by
  simp only [sectorPhase, sectorEnergy_permute]

theorem sectorPhase_succ (CE : ℝ) (n : ℕ) (t : ℝ) (k : Fin (n + 1) → Momentum) :
    sectorPhase CE (n + 1) t k = sectorPhase CE 1 t (fun _ => k 0) *
      sectorPhase CE n t (fun i => k i.succ) := by
  unfold sectorPhase sectorEnergy
  rw [Fin.sum_univ_succ, Fin.sum_univ_one, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem raw_sum_ae {ι : Type*} (n : ℕ) (g : ι → RawSector n) (s : Finset ι) :
    ⇑(∑ q ∈ s, g q : RawSector n) =ᵐ[sectorMeasure n] fun k => ∑ q ∈ s, g q k := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (Polarization n) 2 (sectorMeasure n))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ q ∈ s, g q), ih] with k h hi
      rw [h, Pi.add_apply, hi]

theorem symmetrizer_phase_ae (n : ℕ) (b : (Fin n → Momentum) → ℂ)
    (hb : ∀ k (σ : Equiv.Perm (Fin n)), b (k ∘ σ) = b k) (f g : RawSector n)
    (hfg : g =ᵐ[sectorMeasure n] fun k => b k • f k) :
    symmetrizer n g =ᵐ[sectorMeasure n] fun k => b k • symmetrizer n f k := by
  classical
  have hp (σ : Equiv.Perm (Fin n)) : permutation n σ g =ᵐ[sectorMeasure n]
      fun k => b k • permutation n σ f k := by
    have ht : ∀ᵐ k ∂sectorMeasure n, g (k ∘ σ) = b (k ∘ σ) • f (k ∘ σ) := by
      simpa only [momentumRelabel_apply] using
        (momentumRelabel_preserves n σ).quasiMeasurePreserving.ae hfg
    filter_upwards [permutation_ae n σ g, permutation_ae n σ f, ht] with k hg hf ht
    rw [hg, hf, ht, map_smul, hb]
  have hpall := ae_all_iff.mpr hp
  simp only [symmetrizer_apply]
  filter_upwards [hpall,
    Lp.coeFn_smul ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹)
      (∑ σ : Equiv.Perm (Fin n), permutation n σ g),
    Lp.coeFn_smul ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹)
      (∑ σ : Equiv.Perm (Fin n), permutation n σ f),
    raw_sum_ae n (fun σ => permutation n σ g) Finset.univ,
    raw_sum_ae n (fun σ => permutation n σ f) Finset.univ] with k hp hg hf hsg hsf
  rw [hg, hf, Pi.smul_apply, Pi.smul_apply, hsg, hsf]
  simp only [hp, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem insert_evolution_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ)
    (g : NativePhotonPhysicalField.Sector 1) (f : NativePhotonPhysicalField.Sector n) :
    insert n (evolution hCE 1 t g : RawSector 1) (evolution hCE n t f : RawSector n)
      =ᵐ[sectorMeasure (n + 1)] fun k => sectorPhase CE (n + 1) t k • insert n g f k := by
  have hh : MeasurePreserving (fun k : Fin (n + 1) → Momentum => fun _ : Fin 1 => k 0)
      (sectorMeasure (n + 1)) (sectorMeasure 1) :=
    oneMomentum_preserves.symm.comp (measurePreserving_fst.comp (headTail_preserves n))
  have ht : MeasurePreserving (fun k : Fin (n + 1) → Momentum => fun i => k i.succ)
      (sectorMeasure (n + 1)) (sectorMeasure n) :=
    measurePreserving_snd.comp (headTail_preserves n)
  have hg := hh.quasiMeasurePreserving.ae (evolution_ae hCE 1 t g)
  have hf := ht.quasiMeasurePreserving.ae (evolution_ae hCE n t f)
  filter_upwards [insert_ae n (evolution hCE 1 t g : RawSector 1)
    (evolution hCE n t f : RawSector n), insert_ae n (g : RawSector 1) (f : RawSector n),
    hg, hf] with k hi ho hg hf
  rw [hi, ho, hg, hf, sectorPhase_succ]
  simp only [map_smul, ContinuousLinearMap.smul_apply, smul_smul, sectorPhase]
  congr 1
  ring

theorem physicalInsert_evolution {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ)
    (g : NativePhotonPhysicalField.Sector 1) (f : NativePhotonPhysicalField.Sector n) :
    evolution hCE (n + 1) t (physicalInsert n g f) =
      physicalInsert n (evolution hCE 1 t g) (evolution hCE n t f) := by
  apply Subtype.ext
  apply Lp.ext
  have he := evolution_ae hCE (n + 1) t (physicalInsert n g f)
  have hs := symmetrizer_phase_ae (n + 1) (sectorPhase CE (n + 1) t)
    (sectorPhase_permute CE (n + 1) t) (insert n (g : RawSector 1) (f : RawSector n))
    (insert n (evolution hCE 1 t g : RawSector 1) (evolution hCE n t f : RawSector n))
    (insert_evolution_ae hCE n t g f)
  filter_upwards [he, hs] with k he hs
  exact he.trans hs.symm

theorem createSector_evolution {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ)
    (g : NativePhotonPhysicalField.Sector 1) (f : NativePhotonPhysicalField.Sector n) :
    evolution hCE (n + 1) t (createSector n g f) =
      createSector n (evolution hCE 1 t g) (evolution hCE n t f) := by
  simp only [createSector, ContinuousLinearMap.smul_apply, map_smul, physicalInsert_evolution]

theorem annihilateSector_evolution {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (t : ℝ)
    (g : NativePhotonPhysicalField.Sector 1) (f : NativePhotonPhysicalField.Sector (n + 1)) :
    evolution hCE n t (annihilateSector n g f) =
      annihilateSector n (evolution hCE 1 t g) (evolution hCE (n + 1) t f) := by
  apply ext_inner_left ℂ
  intro x
  let y := evolution hCE n (-t) x
  have hy : evolution hCE n t y = x := by
    change (evolution hCE n t * evolution hCE n (-t)) x = x
    rw [evolution_neg_right, ContinuousLinearMap.one_apply]
  calc
    inner ℂ x (evolution hCE n t (annihilateSector n g f)) =
        inner ℂ y (annihilateSector n g f) := by
      rw [← hy, evolution_inner]
    _ = inner ℂ (createSector n g y) f := (annihilateSector_adjoint n g y f).symm
    _ = inner ℂ (evolution hCE (n + 1) t (createSector n g y))
        (evolution hCE (n + 1) t f) := (evolution_inner hCE (n + 1) t _ _).symm
    _ = inner ℂ (createSector n (evolution hCE 1 t g) x)
        (evolution hCE (n + 1) t f) := by rw [createSector_evolution, hy]
    _ = inner ℂ x (annihilateSector n (evolution hCE 1 t g)
        (evolution hCE (n + 1) t f)) := annihilateSector_adjoint n _ x _

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCreationEvolution
