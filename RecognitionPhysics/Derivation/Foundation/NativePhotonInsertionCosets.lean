import RecognitionPhysics.Derivation.Foundation.NativePhotonTensorInsertion
import RecognitionPhysics.Derivation.Foundation.NativePhotonSymmetrization
import Mathlib.GroupTheory.Perm.Fin

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionCosets

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonBosonicSector NativePhotonTensorInsertion
open NativePhotonSymmetrization
open scoped BigOperators ENNReal

noncomputable section

def tailPermutation (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, σ)

@[simp] theorem tailPermutation_apply_zero (n : ℕ)
    (σ : Equiv.Perm (Fin n)) : tailPermutation n σ 0 = 0 := by
  simp [tailPermutation]

@[simp] theorem tailPermutation_apply_succ (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    tailPermutation n σ i.succ = (σ i).succ := by
  simp [tailPermutation]

theorem decomposeFin_symm_eq_swap_mul_tail (n : ℕ)
    (j : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (j, σ) =
      Equiv.swap 0 j * tailPermutation n σ := by
  ext i
  refine Fin.cases ?_ (fun a => ?_) i
  · simp [Equiv.Perm.mul_apply]
  · simp [Equiv.Perm.mul_apply]

theorem tailPermutation_insert (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (g : RawSector 1) (f : RawSector n) :
    permutation (n + 1) (tailPermutation n σ) (insert n g f) =
      insert n g (permutation n σ f) := by
  have hi :
      ∀ᵐ k ∂sectorMeasure (n + 1), ∀ p : Fin (n + 1) → Fin 3,
        insert n g f (k ∘ tailPermutation n σ) p =
          g (fun _ : Fin 1 => (k ∘ tailPermutation n σ) 0)
            (fun _ : Fin 1 => p 0) *
          f (fun i => (k ∘ tailPermutation n σ) i.succ)
            (fun i => p i.succ) := by
    simpa only [momentumRelabel_apply] using
      (momentumRelabel_preserves (n + 1) (tailPermutation n σ)).quasiMeasurePreserving.ae
        (insert_coefficients_ae n g f)
  have htail :
      MeasurePreserving
        (fun k : Fin (n + 1) → Momentum => fun i : Fin n => k i.succ)
        (sectorMeasure (n + 1)) (sectorMeasure n) :=
    measurePreserving_snd.comp (headTail_preserves n)
  have hp :
      ∀ᵐ k ∂sectorMeasure (n + 1), ∀ p : Fin n → Fin 3,
        permutation n σ f (fun i => k i.succ) p =
          f ((fun i => k i.succ) ∘ σ) (p ∘ σ) :=
    htail.quasiMeasurePreserving.ae (permutation_coordinates_ae n σ f)
  apply Lp.ext
  filter_upwards
    [permutation_coordinates_ae (n + 1) (tailPermutation n σ) (insert n g f),
      hi, insert_coefficients_ae n g (permutation n σ f), hp]
    with k hL hi hR hp
  ext p
  rw [hL p, hi (p ∘ tailPermutation n σ), hR p,
    hp (fun i => p i.succ)]
  simp only [Function.comp_def, tailPermutation_apply_zero,
    tailPermutation_apply_succ]

theorem tailPermutation_insert_of_symmetric (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (g : RawSector 1) (f : RawSector n)
    (hf : f ∈ symmetricSubmodule n) :
    permutation (n + 1) (tailPermutation n σ) (insert n g f) = insert n g f := by
  rw [tailPermutation_insert, hf σ]

theorem decomposeFin_insert_of_symmetric (n : ℕ)
    (j : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (g : RawSector 1) (f : RawSector n)
    (hf : f ∈ symmetricSubmodule n) :
    permutation (n + 1) (Equiv.Perm.decomposeFin.symm (j, σ)) (insert n g f) =
      permutation (n + 1) (Equiv.swap 0 j) (insert n g f) := by
  rw [decomposeFin_symm_eq_swap_mul_tail, ← permutation_mul,
    tailPermutation_insert_of_symmetric n σ g f hf]

theorem permutation_sum_insert_of_symmetric (n : ℕ)
    (g : RawSector 1) (f : RawSector n)
    (hf : f ∈ symmetricSubmodule n) :
    (∑ τ : Equiv.Perm (Fin (n + 1)), permutation (n + 1) τ (insert n g f)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℂ) •
        ∑ j : Fin (n + 1), permutation (n + 1) (Equiv.swap 0 j) (insert n g f) := by
  classical
  calc
    (∑ τ : Equiv.Perm (Fin (n + 1)), permutation (n + 1) τ (insert n g f)) =
        ∑ q : Fin (n + 1) × Equiv.Perm (Fin n),
          permutation (n + 1) (Equiv.Perm.decomposeFin.symm q) (insert n g f) := by
      exact (Equiv.sum_comp (Equiv.Perm.decomposeFin (n := n)).symm
        (fun τ : Equiv.Perm (Fin (n + 1)) =>
          permutation (n + 1) τ (insert n g f))).symm
    _ = ∑ j : Fin (n + 1), ∑ σ : Equiv.Perm (Fin n),
          permutation (n + 1) (Equiv.Perm.decomposeFin.symm (j, σ)) (insert n g f) := by
      rw [Fintype.sum_prod_type]
    _ = ∑ j : Fin (n + 1), ∑ _σ : Equiv.Perm (Fin n),
          permutation (n + 1) (Equiv.swap 0 j) (insert n g f) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro σ _
      exact decomposeFin_insert_of_symmetric n j σ g f hf
    _ = ∑ j : Fin (n + 1), (Fintype.card (Equiv.Perm (Fin n)) : ℂ) •
          permutation (n + 1) (Equiv.swap 0 j) (insert n g f) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℂ) •
          ∑ j : Fin (n + 1), permutation (n + 1) (Equiv.swap 0 j) (insert n g f) := by
      rw [Finset.smul_sum]

theorem symmetrizer_insert_eq_swap_average (n : ℕ)
    (g : RawSector 1) (f : RawSector n)
    (hf : f ∈ symmetricSubmodule n) :
    symmetrizer (n + 1) (insert n g f) = ((n + 1 : ℂ)⁻¹) •
        ∑ j : Fin (n + 1), permutation (n + 1) (Equiv.swap 0 j) (insert n g f) := by
  classical
  have hcardNat : Fintype.card (Equiv.Perm (Fin (n + 1))) =
        (n + 1) * Fintype.card (Equiv.Perm (Fin n)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_congr (Equiv.Perm.decomposeFin (n := n))
  have hcard : (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℂ) =
        (n + 1 : ℂ) * (Fintype.card (Equiv.Perm (Fin n)) : ℂ) := by
    exact_mod_cast hcardNat
  have hc : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm (Fin n)))
  have hscalar : (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℂ)⁻¹ *
          (Fintype.card (Equiv.Perm (Fin n)) : ℂ) = (n + 1 : ℂ)⁻¹ := by
    rw [hcard]
    calc
      ((n + 1 : ℂ) * (Fintype.card (Equiv.Perm (Fin n)) : ℂ))⁻¹ *
          (Fintype.card (Equiv.Perm (Fin n)) : ℂ) = (n + 1 : ℂ)⁻¹ *
            ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ *
              (Fintype.card (Equiv.Perm (Fin n)) : ℂ)) := by
        rw [mul_inv_rev]
        ring
      _ = (n + 1 : ℂ)⁻¹ := by rw [inv_mul_cancel₀ hc, mul_one]
  rw [symmetrizer_apply, permutation_sum_insert_of_symmetric n g f hf, smul_smul, hscalar]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionCosets
