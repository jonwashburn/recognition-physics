import RecognitionPhysics.Derivation.Foundation.NativePhotonFreeField
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Topology.Algebra.Module.LinearMap

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonBosonicSector

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open scoped ENNReal

noncomputable section

def momentumRelabel (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (Fin n → Momentum) ≃ᵐ (Fin n → Momentum) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin n => Momentum) σ.symm

theorem momentumRelabel_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (k : Fin n → Momentum) :
    momentumRelabel n σ k = k ∘ σ := by
  funext i
  simpa only [momentumRelabel, Equiv.symm_apply_apply, Function.comp_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => Momentum)
      σ.symm k (σ i))

theorem momentumRelabel_preserves (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (momentumRelabel n σ) (sectorMeasure n) (sectorMeasure n) :=
  sectorRelabel_preserves n σ.symm

def labelRelabel (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n → Fin 3) where
  toFun p := p ∘ σ.symm
  invFun p := p ∘ σ
  left_inv p := by
    funext i
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
  right_inv p := by
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

def polarizationPermutation (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Polarization n ≃ₗᵢ[ℂ] Polarization n :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (labelRelabel n σ)

theorem polarizationPermutation_apply (n : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Polarization n) (p : Fin n → Fin 3) :
    polarizationPermutation n σ v p = v (p ∘ σ) := rfl

def polarizationMap (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Polarization n →L[ℂ] Polarization n :=
  (polarizationPermutation n σ).toLinearIsometry.toContinuousLinearMap

theorem polarizationMap_apply (n : ℕ) (σ : Equiv.Perm (Fin n))
    (v : Polarization n) (p : Fin n → Fin 3) :
    polarizationMap n σ v p = v (p ∘ σ) := rfl

def momentumPullback (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    RawSector n →ₗᵢ[ℂ] RawSector n :=
  Lp.compMeasurePreservingₗᵢ ℂ (momentumRelabel n σ) (momentumRelabel_preserves n σ)

theorem momentumPullback_ae (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : RawSector n) :
    momentumPullback n σ f =ᵐ[sectorMeasure n] fun k => f (k ∘ σ) := by
  change Lp.compMeasurePreserving (momentumRelabel n σ) (momentumRelabel_preserves n σ) f
    =ᵐ[sectorMeasure n] fun k => f (k ∘ σ)
  filter_upwards [Lp.coeFn_compMeasurePreserving f (momentumRelabel_preserves n σ)] with k hk
  simpa only [Function.comp_apply, momentumRelabel_apply] using hk

def permutation (n : ℕ) (σ : Equiv.Perm (Fin n)) : RawSector n →L[ℂ] RawSector n :=
  ((polarizationMap n σ).compLpL 2 (sectorMeasure n)).comp
    (momentumPullback n σ).toContinuousLinearMap

theorem permutation_ae (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : RawSector n) :
    permutation n σ f =ᵐ[sectorMeasure n]
      fun k => polarizationMap n σ (f (k ∘ σ)) := by
  filter_upwards [(polarizationMap n σ).coeFn_compLpL (momentumPullback n σ f),
    momentumPullback_ae n σ f] with k hk hp
  change ((polarizationMap n σ).compLpL 2 (sectorMeasure n) (momentumPullback n σ f)) k =
    polarizationMap n σ (f (k ∘ σ))
  rw [hk, hp]

theorem permutation_coordinates_ae (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : RawSector n) :
    ∀ᵐ k ∂sectorMeasure n, ∀ p : Fin n → Fin 3,
      permutation n σ f k p = f (k ∘ σ) (p ∘ σ) := by
  filter_upwards [permutation_ae n σ f] with k hk
  intro p
  rw [hk, polarizationMap_apply]

theorem permutation_one (n : ℕ) (f : RawSector n) : permutation n 1 f = f := by
  apply Lp.ext
  filter_upwards [permutation_ae n 1 f] with k hk
  rw [hk]
  ext p
  simp only [polarizationMap_apply, Equiv.Perm.one_apply, Function.comp_def]

theorem permutation_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) (f : RawSector n) :
    permutation n σ (permutation n τ f) = permutation n (σ * τ) f := by
  have hp : ∀ᵐ k ∂sectorMeasure n, permutation n τ f (k ∘ σ) =
      polarizationMap n τ (f ((k ∘ σ) ∘ τ)) := by
    simpa only [momentumRelabel_apply] using
      (momentumRelabel_preserves n σ).quasiMeasurePreserving.ae (permutation_ae n τ f)
  apply Lp.ext
  filter_upwards [permutation_ae n σ (permutation n τ f), hp,
    permutation_ae n (σ * τ) f] with k hσ hτ hστ
  rw [hσ, hτ, hστ]
  ext p
  simp only [polarizationMap_apply, Function.comp_def, Equiv.Perm.mul_apply]

theorem permutation_sectorOperator {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : RawSector n) :
    permutation n σ (sectorOperator hCE n f) =
      sectorOperator hCE n (permutation n σ f) := by
  have hp : ∀ᵐ k ∂sectorMeasure n, sectorOperator hCE n f (k ∘ σ) =
      (sectorEnergy CE n (k ∘ σ) : ℂ) • f (k ∘ σ) := by
    simpa only [momentumRelabel_apply] using
      (momentumRelabel_preserves n σ).quasiMeasurePreserving.ae (sectorOperator_ae hCE n f)
  apply Lp.ext
  filter_upwards [permutation_ae n σ (sectorOperator hCE n f), hp,
    sectorOperator_ae hCE n (permutation n σ f), permutation_ae n σ f]
    with k h₁ h₂ h₃ h₄
  simp only [h₁, h₂, h₃, h₄, map_smul, sectorEnergy_permute]

def symmetricSubmodule (n : ℕ) : Submodule ℂ (RawSector n) where
  carrier := {f | ∀ σ : Equiv.Perm (Fin n), permutation n σ f = f}
  zero_mem' := by
    intro σ
    exact map_zero _
  add_mem' := by
    intro f g hf hg σ
    rw [map_add, hf σ, hg σ]
  smul_mem' := by
    intro c f hf σ
    rw [map_smul, hf σ]

theorem mem_symmetricSubmodule (n : ℕ) (f : RawSector n) :
    f ∈ symmetricSubmodule n ↔ ∀ σ : Equiv.Perm (Fin n), permutation n σ f = f := Iff.rfl

theorem symmetricSubmodule_isClosed (n : ℕ) :
    IsClosed (symmetricSubmodule n : Set (RawSector n)) := by
  have heq : (symmetricSubmodule n : Set (RawSector n)) =
      ⋂ σ : Equiv.Perm (Fin n), {f : RawSector n | permutation n σ f = f} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [heq]
  exact isClosed_iInter fun σ => isClosed_eq (permutation n σ).continuous continuous_id

abbrev Sector (n : ℕ) : Type := symmetricSubmodule n

instance sectorCompleteSpace (n : ℕ) : CompleteSpace (Sector n) :=
  (symmetricSubmodule_isClosed n).completeSpace_coe

theorem sectorOperator_mem {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (f : RawSector n) (hf : f ∈ symmetricSubmodule n) :
    sectorOperator hCE n f ∈ symmetricSubmodule n := by
  intro σ
  rw [permutation_sectorOperator, hf σ]

def energy {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) : Sector n →L[ℂ] Sector n :=
  ((sectorOperator hCE n).comp (symmetricSubmodule n).subtypeL).codRestrict
    (symmetricSubmodule n) (fun f => sectorOperator_mem hCE n f f.property)

theorem energy_coe {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    (energy hCE n f : RawSector n) = sectorOperator hCE n f := rfl

theorem energy_ae {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    (energy hCE n f : RawSector n) =ᵐ[sectorMeasure n]
      fun k => (sectorEnergy CE n k : ℂ) • (f : RawSector n) k := sectorOperator_ae hCE n f

theorem energy_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) :
    IsSelfAdjoint (energy hCE n) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro f g
  change inner ℂ (sectorOperator hCE n (f : RawSector n)) (g : RawSector n) =
    inner ℂ (f : RawSector n) (sectorOperator hCE n (g : RawSector n))
  exact (sectorOperator_isSelfAdjoint hCE n).isSymmetric (f : RawSector n) (g : RawSector n)

theorem energy_nonneg {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ) (f : Sector n) :
    0 ≤ (inner ℂ f (energy hCE n f)).re := by
  change 0 ≤ (inner ℂ (f : RawSector n) (sectorOperator hCE n (f : RawSector n))).re
  exact sectorOperator_nonneg hCE n f

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonBosonicSector
