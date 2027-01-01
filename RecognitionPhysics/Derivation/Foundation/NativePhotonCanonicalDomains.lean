import RecognitionPhysics.Derivation.Foundation.NativePhotonMixedSwap
import RecognitionPhysics.Derivation.Foundation.NativePhotonFockNumberBounds

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCanonicalDomains

open NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonFockNumberBounds NativePhotonMixedSwap
open NativePhotonTensorInsertion NativePhotonSymmetrization
open NativePhotonBosonicSector (symmetricSubmodule permutation_one)
open scoped ENNReal

noncomputable section

theorem createSector_norm_sq_of_symmetric (n : ℕ) (g : Sector 1) (f : Sector n)
    (hs : insert n g f ∈ symmetricSubmodule (n + 1)) :
    ‖createSector n g f‖ ^ 2 = ((n : ℝ) + 1) * (‖g‖ ^ 2 * ‖f‖ ^ 2) := by
  have hi : ‖physicalInsert n g f‖ = ‖g‖ * ‖f‖ := by
    change ‖symmetrizer (n + 1) (insert n g f)‖ = _
    rw [symmetrizer_fixes (n + 1) _ hs, insert_norm]
    rfl
  change ‖(Real.sqrt (n + 1) : ℂ) • physicalInsert n g f‖ ^ 2 = _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by positivity), hi,
    mul_pow]

theorem createSector_norm_sq_zero (g : Sector 1) (f : Sector 0) :
    ‖createSector 0 g f‖ ^ 2 = ‖g‖ ^ 2 * ‖f‖ ^ 2 := by
  have hs : insert 0 g f ∈ symmetricSubmodule 1 := by
    intro σ
    have he : σ = 1 := by
      apply Equiv.ext
      intro i
      exact Subsingleton.elim _ _
    rw [he, permutation_one]
  simpa only [Nat.cast_zero, zero_add, one_mul] using
    createSector_norm_sq_of_symmetric 0 g f hs

def shiftedAnnihilationNormSq (g : Sector 1) (ψ : Carrier) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ‖annihilateSector n g (ψ (n + 1))‖ ^ 2

theorem createSector_norm_sq (g : Sector 1) (ψ : Carrier) (n : ℕ) :
    ‖createSector n g (ψ n)‖ ^ 2 =
      ‖g‖ ^ 2 * ‖ψ n‖ ^ 2 + shiftedAnnihilationNormSq g ψ n := by
  cases n with
  | zero => simpa only [shiftedAnnihilationNormSq, add_zero] using
      createSector_norm_sq_zero g (ψ 0)
  | succ n => exact createSector_norm_sq_succ n g (ψ (n + 1))

theorem hasSum_shiftedAnnihilationNormSq (g : Sector 1) (ψ : Carrier)
    (hψ : ψ ∈ (annihilation g).domain) :
    HasSum (shiftedAnnihilationNormSq g ψ) (‖annihilation g ⟨ψ, hψ⟩‖ ^ 2) := by
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Finset.sum_range_one, shiftedAnnihilationNormSq, sub_zero] using
    hasSum_norm_sq (annihilation g ⟨ψ, hψ⟩)

theorem hasSum_creation_sector_norm_sq (g : Sector 1) (ψ : Carrier)
    (hψ : ψ ∈ (creation g).domain) :
    HasSum (fun n => ‖createSector n g (ψ n)‖ ^ 2)
      (‖creation g ⟨ψ, hψ⟩‖ ^ 2) := by
  let η : Carrier := creation g ⟨ψ, hψ⟩
  have hzero : η 0 = 0 := rfl
  simpa only [Finset.sum_range_one, hzero, norm_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero] using
    ((hasSum_nat_add_iff' 1).mpr (hasSum_norm_sq η))

theorem annihilation_domain_le_creation (g : Sector 1) :
    (annihilation g).domain ≤ (creation g).domain := by
  intro ψ hψ
  have hs : Summable (fun n => ‖createSector n g (ψ n)‖ ^ 2) := by
    have h := ((hasSum_norm_sq ψ).mul_left (‖g‖ ^ 2)).add
      (hasSum_shiftedAnnihilationNormSq g ψ hψ)
    have he : (fun n => ‖createSector n g (ψ n)‖ ^ 2) =
        (fun n => ‖g‖ ^ 2 * ‖ψ n‖ ^ 2 + shiftedAnnihilationNormSq g ψ n) :=
      funext (createSector_norm_sq g ψ)
    rw [he]
    exact h.summable
  change Memℓp (NativePhotonFockShift.raiseFamily (fun n => createSector n g) ψ) 2
  have ht : Summable (fun n =>
      ‖NativePhotonFockShift.raiseFamily (fun m => createSector m g) ψ n‖ ^ 2) := by
    apply (summable_nat_add_iff 1).mp
    exact hs
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using ht

theorem annihilateSector_norm_sq_le_create (n : ℕ) (g : Sector 1)
    (f : Sector (n + 1)) :
    ‖annihilateSector n g f‖ ^ 2 ≤ ‖createSector (n + 1) g f‖ ^ 2 := by
  calc
    ‖annihilateSector n g f‖ ^ 2 ≤
        ‖g‖ ^ 2 * ‖f‖ ^ 2 + ‖annihilateSector n g f‖ ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg ‖g‖) (sq_nonneg ‖f‖)]
    _ = ‖createSector (n + 1) g f‖ ^ 2 := (createSector_norm_sq_succ n g f).symm

set_option diagnostics true in
theorem summable_annihilation_of_creation (g : Sector 1) (ψ : Carrier)
    (hψ : ψ ∈ (creation g).domain) :
    Summable (fun n => ‖annihilateSector n g (ψ (n + 1))‖ ^ 2) := by
  have hs : Summable (fun n => ‖createSector n g (ψ n)‖ ^ 2) :=
    (hasSum_creation_sector_norm_sq g ψ hψ).summable
  have ht : Summable (fun n => ‖createSector (n + 1) g (ψ (n + 1))‖ ^ 2) :=
    (summable_nat_add_iff (f := fun n => ‖createSector n g (ψ n)‖ ^ 2) 1).mpr hs
  exact Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => annihilateSector_norm_sq_le_create n g (ψ (n + 1))) ht

theorem creation_domain_le_annihilation (g : Sector 1) :
    (creation g).domain ≤ (annihilation g).domain := by
  intro ψ hψ
  apply (annihilation_domain g ψ).mpr
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    summable_annihilation_of_creation g ψ hψ

theorem creation_domain_eq_annihilation (g : Sector 1) :
    (creation g).domain = (annihilation g).domain :=
  le_antisymm (creation_domain_le_annihilation g) (annihilation_domain_le_creation g)

theorem creation_norm_sq_eq (g : Sector 1) (ψ : Carrier)
    (hc : ψ ∈ (creation g).domain) (ha : ψ ∈ (annihilation g).domain) :
    ‖creation g ⟨ψ, hc⟩‖ ^ 2 =
      ‖g‖ ^ 2 * ‖ψ‖ ^ 2 + ‖annihilation g ⟨ψ, ha⟩‖ ^ 2 := by
  have h := hasSum_creation_sector_norm_sq g ψ hc
  have he : (fun n => ‖createSector n g (ψ n)‖ ^ 2) =
      (fun n => ‖g‖ ^ 2 * ‖ψ n‖ ^ 2 + shiftedAnnihilationNormSq g ψ n) :=
    funext (createSector_norm_sq g ψ)
  rw [he] at h
  exact h.unique (((hasSum_norm_sq ψ).mul_left (‖g‖ ^ 2)).add
    (hasSum_shiftedAnnihilationNormSq g ψ ha))

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCanonicalDomains
