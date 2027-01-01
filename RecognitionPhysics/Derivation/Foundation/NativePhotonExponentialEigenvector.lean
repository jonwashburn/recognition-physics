import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialVector
import RecognitionPhysics.Derivation.Foundation.NativePhotonCanonicalRelation
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialEigenvector

open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonCreation NativePhotonFockOperators
open NativePhotonFockNumberBounds NativePhotonExponentialVector
open NativePhotonCanonicalRelation
open scoped InnerProductSpace
noncomputable section

theorem createSector_exponentialSector (g : Sector 1) (n : ℕ) :
    createSector n g (exponentialSector g n) =
      ((n + 1 : ℕ) : ℂ) • exponentialSector g (n + 1) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hs : ((n + 1 : ℕ) : ℂ) * (1 / ((n + 1 : ℕ) : ℂ)) = 1 := by field_simp [hn]
  rw [exponentialSector_succ, smul_smul, hs, one_smul]

theorem annihilateSector_exponentialSector (g h : Sector 1) (n : ℕ) :
    annihilateSector n h (exponentialSector g (n + 1)) =
      inner ℂ h g • exponentialSector g n := by
  induction n with
  | zero =>
      rw [exponentialSector_succ g 0, map_smul, annihilate_create_zero]
      simp
  | succ n ih =>
      rw [exponentialSector_succ g (n + 1), map_smul, annihilate_create_succ, ih,
        map_smul, createSector_exponentialSector, smul_smul, ← add_smul, smul_smul]
      congr 1
      have hn : (n : ℂ) + 1 + 1 ≠ 0 := by
        exact_mod_cast (show n + 1 + 1 ≠ 0 by omega)
      simp only [Nat.cast_add, Nat.cast_one]
      field_simp [hn] <;> ring

theorem annihilation_exponentialVector (g h : Sector 1) :
    annihilation h ⟨exponentialVector g, exponentialVector_mem_annihilation g h⟩ =
      inner ℂ h g • exponentialVector g := by
  apply lp.ext
  funext n
  change annihilateSector n h (exponentialSector g (n + 1)) =
    inner ℂ h g • exponentialSector g n
  exact annihilateSector_exponentialSector g h n

theorem annihilation_exponentialVector_of_mem (g h : Sector 1)
    (hmem : exponentialVector g ∈ (annihilation h).domain) :
    annihilation h ⟨exponentialVector g, hmem⟩ = inner ℂ h g • exponentialVector g := by
  exact annihilation_exponentialVector g h

theorem exponentialSector_succ_norm_sq (g : Sector 1) (n : ℕ) :
    ‖exponentialSector g (n + 1)‖ ^ 2 =
      (‖g‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) * ‖exponentialSector g n‖ ^ 2 := by
  have hc := annihilateSector_adjoint n g (exponentialSector g n) (exponentialSector g (n + 1))
  rw [createSector_exponentialSector, annihilateSector_exponentialSector] at hc
  simp only [inner_smul_left, inner_smul_right, map_natCast,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at hc
  have hm : ((n + 1 : ℕ) : ℝ) * ‖exponentialSector g (n + 1)‖ ^ 2 =
      ‖g‖ ^ 2 * ‖exponentialSector g n‖ ^ 2 := by exact_mod_cast hc
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  calc
    ‖exponentialSector g (n + 1)‖ ^ 2 =
        (‖g‖ ^ 2 * ‖exponentialSector g n‖ ^ 2) / ((n + 1 : ℕ) : ℝ) := by
      apply (eq_div_iff (ne_of_gt hn)).2
      exact (mul_comm _ _).trans hm
    _ = (‖g‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) * ‖exponentialSector g n‖ ^ 2 := by ring

theorem exponentialSector_norm_sq (g : Sector 1) (n : ℕ) :
    ‖exponentialSector g n‖ ^ 2 = (‖g‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero =>
      simp only [exponentialSector_zero, vacuumSector_norm,
        one_pow, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  | succ n ih =>
      rw [exponentialSector_succ_norm_sq, ih]
      exact (factorial_term_succ (‖g‖ ^ 2) n).symm

theorem exponentialVector_norm_sq_series (g : Sector 1) :
    ‖exponentialVector g‖ ^ 2 = ∑' n : ℕ, (‖g‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  rw [← (hasSum_norm_sq (exponentialVector g)).tsum_eq]
  apply tsum_congr
  intro n
  exact exponentialSector_norm_sq g n

theorem exponentialVector_norm_sq (g : Sector 1) :
    ‖exponentialVector g‖ ^ 2 = Real.exp (‖g‖ ^ 2) := by
  have hs : HasSum (fun n : ℕ => (‖g‖ ^ 2) ^ n / (n.factorial : ℝ))
      (Real.exp (‖g‖ ^ 2)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ℝ (‖g‖ ^ 2)
  have hn : HasSum (fun n : ℕ => (‖g‖ ^ 2) ^ n / (n.factorial : ℝ))
      (‖exponentialVector g‖ ^ 2) := by
    simpa only [exponentialVector_apply, exponentialSector_norm_sq] using
      hasSum_norm_sq (exponentialVector g)
  exact hn.unique hs

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialEigenvector
