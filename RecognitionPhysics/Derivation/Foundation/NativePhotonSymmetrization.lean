import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Module.NatInt
import Mathlib.Analysis.Normed.Group.Basic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSymmetrization

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonBosonicSector NativePhotonTransverseSector
open scoped BigOperators ENNReal

noncomputable section

theorem permutation_norm (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : RawSector n) :
    ‖permutation n σ f‖ = ‖f‖ := by
  have hp : ∀ᵐ k ∂sectorMeasure n,
      ‖permutation n σ f k‖ = ‖momentumPullback n σ f k‖ := by
    filter_upwards [permutation_ae n σ f, momentumPullback_ae n σ f] with k hu hm
    rw [hu, hm]
    change ‖polarizationPermutation n σ (f (k ∘ σ))‖ = ‖f (k ∘ σ)‖
    exact (polarizationPermutation n σ).norm_map _
  have hn : ‖permutation n σ f‖ = ‖momentumPullback n σ f‖ :=
    le_antisymm (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.le))
      (Lp.norm_le_norm_of_ae_le (hp.mono fun _ h => h.ge))
  exact hn.trans ((momentumPullback n σ).norm_map f)

theorem update_comp_permutation (n : ℕ) (σ : Equiv.Perm (Fin n))
    (p : Fin n → Fin 3) (j : Fin n) (a : Fin 3) :
    (Function.update p j a) ∘ σ = Function.update (p ∘ σ) (σ.symm j) a := by
  simpa only [Equiv.apply_symm_apply] using
    (Function.update_comp_eq_of_injective p σ.injective (σ.symm j) a)

theorem divergenceValue_permutation (n : ℕ) (σ : Equiv.Perm (Fin n))
    (j : Fin n) (p : Fin n → Fin 3) (k : Fin n → Momentum) (v : Polarization n) :
    divergenceValue n j p k (polarizationMap n σ v) =
      divergenceValue n (σ.symm j) (p ∘ σ) (k ∘ σ) v := by
  unfold divergenceValue
  apply Finset.sum_congr rfl
  intro a _
  rw [polarizationMap_apply, update_comp_permutation]
  simp only [cubicRow, Function.comp_apply, Equiv.apply_symm_apply]

theorem permutation_divergence_ae (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : RawSector n) :
    ∀ᵐ k ∂sectorMeasure n, ∀ (j : Fin n) (p : Fin n → Fin 3),
      divergenceValue n j p k (permutation n σ f k) =
        divergenceValue n (σ.symm j) (p ∘ σ) (k ∘ σ) (f (k ∘ σ)) := by
  filter_upwards [permutation_ae n σ f] with k hk
  intro j p
  rw [hk]
  exact divergenceValue_permutation n σ j p k (f (k ∘ σ))

theorem permutation_mem_transverse (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : RawSector n) (hf : f ∈ transverseSubmodule n) :
    permutation n σ f ∈ transverseSubmodule n := by
  have ht : ∀ᵐ k ∂sectorMeasure n, ∀ (j : Fin n) (p : Fin n → Fin 3),
      divergenceValue n j p (k ∘ σ) (f (k ∘ σ)) = 0 := by
    simpa only [momentumRelabel_apply] using
      (momentumRelabel_preserves n σ).quasiMeasurePreserving.ae
        ((mem_transverseSubmodule_iff_ae n f).mp hf)
  apply (mem_transverseSubmodule_iff_ae n _).mpr
  filter_upwards [permutation_divergence_ae n σ f, ht] with k hc hk
  intro j p
  exact (hc j p).trans (hk (σ.symm j) (p ∘ σ))

def symmetrizer (n : ℕ) : RawSector n →L[ℂ] RawSector n :=
  ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) •
    ∑ σ : Equiv.Perm (Fin n), permutation n σ

theorem symmetrizer_apply (n : ℕ) (f : RawSector n) :
    symmetrizer n f = ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) •
      ∑ σ : Equiv.Perm (Fin n), permutation n σ f := by
  simp only [symmetrizer, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]

theorem symmetrizer_mem_symmetric (n : ℕ) (f : RawSector n) :
    symmetrizer n f ∈ symmetricSubmodule n := by
  intro τ
  rw [symmetrizer_apply, map_smul, map_sum]
  simp only [permutation_mul]
  have hs : (∑ σ : Equiv.Perm (Fin n), permutation n (τ * σ) f) =
      ∑ σ : Equiv.Perm (Fin n), permutation n σ f := by
    simpa only [Equiv.coe_mulLeft] using
      Equiv.sum_comp (Equiv.mulLeft τ) (fun σ : Equiv.Perm (Fin n) => permutation n σ f)
  rw [hs]

theorem symmetrizer_fixes (n : ℕ) (f : RawSector n) (hf : f ∈ symmetricSubmodule n) :
    symmetrizer n f = f := by
  have hfixed : ∀ σ : Equiv.Perm (Fin n), permutation n σ f = f := hf
  have hcard : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm (Fin n)))
  have hs : (∑ σ : Equiv.Perm (Fin n), permutation n σ f) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) • f := by
    simp only [hfixed, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [symmetrizer_apply, hs, smul_smul, inv_mul_cancel₀ hcard, one_smul]

theorem symmetrizer_idempotent (n : ℕ) (f : RawSector n) :
    symmetrizer n (symmetrizer n f) = symmetrizer n f :=
  symmetrizer_fixes n _ (symmetrizer_mem_symmetric n f)

theorem symmetrizer_norm_le (n : ℕ) (f : RawSector n) : ‖symmetrizer n f‖ ≤ ‖f‖ := by
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin n)))
  have hs : ‖∑ σ : Equiv.Perm (Fin n), permutation n σ f‖ ≤
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ‖f‖ := by
    calc
      ‖∑ σ : Equiv.Perm (Fin n), permutation n σ f‖ ≤
          ∑ σ : Equiv.Perm (Fin n), ‖permutation n σ f‖ := norm_sum_le _ _
      _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ‖f‖ := by
        simp only [permutation_norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    ‖symmetrizer n f‖ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ‖∑ σ : Equiv.Perm (Fin n), permutation n σ f‖ := by
      rw [symmetrizer_apply, norm_smul]
      simp
    _ ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
        ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ‖f‖) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hcard.le)
    _ = ‖f‖ := by rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

theorem symmetrizer_opNorm_le (n : ℕ) : ‖symmetrizer n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using symmetrizer_norm_le n f

theorem symmetrizer_mem_transverse (n : ℕ) (f : RawSector n)
    (hf : f ∈ transverseSubmodule n) : symmetrizer n f ∈ transverseSubmodule n := by
  rw [symmetrizer_apply]
  apply (transverseSubmodule n).smul_mem
  apply (transverseSubmodule n).sum_mem
  intro σ _
  exact permutation_mem_transverse n σ f hf

theorem symmetrizer_mem_physical (n : ℕ) (f : RawSector n)
    (hf : f ∈ transverseSubmodule n) :
    symmetrizer n f ∈ NativePhotonPhysicalField.physicalSubmodule n :=
  ⟨symmetrizer_mem_symmetric n f, symmetrizer_mem_transverse n f hf⟩

def physicalSymmetrizer (n : ℕ) : NativePhotonTransverseSector.Sector n →L[ℂ]
    NativePhotonPhysicalField.Sector n :=
  ((symmetrizer n).comp (transverseSubmodule n).subtypeL).codRestrict
    (NativePhotonPhysicalField.physicalSubmodule n)
    (fun f => symmetrizer_mem_physical n f f.property)

theorem physicalSymmetrizer_coe (n : ℕ) (f : NativePhotonTransverseSector.Sector n) :
    (physicalSymmetrizer n f : RawSector n) = symmetrizer n (f : RawSector n) := rfl

theorem physicalSymmetrizer_norm_le (n : ℕ) (f : NativePhotonTransverseSector.Sector n) :
    ‖physicalSymmetrizer n f‖ ≤ ‖f‖ := symmetrizer_norm_le n (f : RawSector n)

theorem physicalSymmetrizer_opNorm_le (n : ℕ) : ‖physicalSymmetrizer n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using physicalSymmetrizer_norm_le n f

theorem physicalSymmetrizer_fixes (n : ℕ) (f : NativePhotonPhysicalField.Sector n) :
    physicalSymmetrizer n ⟨(f : RawSector n), f.property.2⟩ = f := by
  apply Subtype.ext
  exact symmetrizer_fixes n (f : RawSector n) f.property.1

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonSymmetrization
