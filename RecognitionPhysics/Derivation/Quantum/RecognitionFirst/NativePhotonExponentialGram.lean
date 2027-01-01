import RecognitionPhysics.Derivation.Foundation.NativePhotonExponentialEigenvector
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Inner product of exponential vectors

The sector expansion gives the exponential of the one-particle
inner product. The normalization of the vectors is part of this formula.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialGram

open RecognitionPhysics.Derivation.Foundation
open NativePhotonPhysicalField NativePhotonPhysicalVacuum NativePhotonCreation
open NativePhotonExponentialVector NativePhotonExponentialEigenvector
open scoped InnerProductSpace

theorem exponentialSector_inner_succ (g h : Sector 1) (n : ℕ) :
    inner ℂ (exponentialSector g (n + 1)) (exponentialSector h (n + 1)) =
      (inner ℂ g h / ((n + 1 : ℕ) : ℂ)) *
        inner ℂ (exponentialSector g n) (exponentialSector h n) := by
  have hc := annihilateSector_adjoint n g
    (exponentialSector g n) (exponentialSector h (n + 1))
  rw [createSector_exponentialSector, annihilateSector_exponentialSector] at hc
  simp only [inner_smul_left, inner_smul_right, map_natCast] at hc
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show n + 1 ≠ 0 by omega)
  calc
    inner ℂ (exponentialSector g (n + 1)) (exponentialSector h (n + 1)) =
        (inner ℂ g h * inner ℂ (exponentialSector g n) (exponentialSector h n)) /
          ((n + 1 : ℕ) : ℂ) := by
      apply (eq_div_iff hn).2
      exact (mul_comm _ _).trans hc
    _ = _ := by ring

private theorem complex_factorial_term_succ (z : ℂ) (n : ℕ) :
    z ^ (n + 1) / ((n + 1).factorial : ℂ) =
      (z / ((n + 1 : ℕ) : ℂ)) * (z ^ n / (n.factorial : ℂ)) := by
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, div_mul_div_comm]

theorem exponentialSector_inner (g h : Sector 1) (n : ℕ) :
    inner ℂ (exponentialSector g n) (exponentialSector h n) =
      (inner ℂ g h) ^ n / (n.factorial : ℂ) := by
  induction n with
  | zero =>
      change inner ℂ vacuumSector vacuumSector =
        (inner ℂ g h) ^ 0 / (Nat.factorial 0 : ℂ)
      rw [inner_self_eq_norm_sq_to_K, vacuumSector_norm]
      norm_num
  | succ n ih =>
      rw [exponentialSector_inner_succ, ih]
      exact (complex_factorial_term_succ (inner ℂ g h) n).symm

theorem exponentialVector_inner_hasSum (g h : Sector 1) :
    HasSum (fun n : ℕ => (inner ℂ g h) ^ n / (n.factorial : ℂ))
      (inner ℂ (exponentialVector g) (exponentialVector h)) := by
  simpa only [exponentialVector_apply, exponentialSector_inner] using
    (lp.hasSum_inner (𝕜 := ℂ) (exponentialVector g) (exponentialVector h))

theorem exponentialVector_inner (g h : Sector 1) :
    inner ℂ (exponentialVector g) (exponentialVector h) =
      Complex.exp (inner ℂ g h) := by
  have hs : HasSum (fun n : ℕ => (inner ℂ g h) ^ n / (n.factorial : ℂ))
      (Complex.exp (inner ℂ g h)) := by
    simpa only [Complex.exp_eq_exp_ℂ] using
      (NormedSpace.expSeries_div_hasSum_exp ℂ (inner ℂ g h))
  exact (exponentialVector_inner_hasSum g h).unique hs

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialGram
