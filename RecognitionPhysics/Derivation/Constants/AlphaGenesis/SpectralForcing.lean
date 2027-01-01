import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.GapWeight.Formula
import RecognitionPhysics.Derivation.Constants.GapWeight.Projection
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.PatternForcing

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis

noncomputable section

open RecognitionPhysics.Spectral
open Constants.GapWeight

theorem normSq_omega8_pow_sub_one (k : ℕ) :
    Complex.normSq (omega8 ^ k - 1) =
      4 * (Real.sin ((k : ℝ) * Real.pi / 8)) ^ 2 := by

  have hpow : omega8 ^ k = Complex.exp ((-((k : ℝ) * Real.pi / 4) : ℝ) * Complex.I) := by
    unfold omega8
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, Complex.exp_mul_I]

  have hcos : Complex.cos ((-((k : ℝ) * Real.pi / 4) : ℝ) : ℂ) =
      ((Real.cos (-((k : ℝ) * Real.pi / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos]
  have hsin : Complex.sin ((-((k : ℝ) * Real.pi / 4) : ℝ) : ℂ) =
      ((Real.sin (-((k : ℝ) * Real.pi / 4)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin]
  rw [hcos, hsin]
  set θ : ℝ := -((k : ℝ) * Real.pi / 4) with hθ
  have hrw : (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - 1
      = ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hrw, Complex.normSq_add_mul_I]

  have hpyth : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have h2 : (Real.cos θ - 1) ^ 2 + (Real.sin θ) ^ 2 = 2 - 2 * Real.cos θ := by
    nlinarith [hpyth]
  rw [h2]

  have hcos_even : Real.cos θ = Real.cos ((k : ℝ) * Real.pi / 4) := by
    rw [hθ, Real.cos_neg]
  rw [hcos_even]

  have hcos2 : Real.cos (2 * ((k : ℝ) * Real.pi / 8)) =
      2 * Real.cos ((k : ℝ) * Real.pi / 8) ^ 2 - 1 :=
    Real.cos_two_mul ((k : ℝ) * Real.pi / 8)
  have harg : 2 * ((k : ℝ) * Real.pi / 8) = (k : ℝ) * Real.pi / 4 := by ring
  rw [harg] at hcos2
  have hsq : Real.sin ((k : ℝ) * Real.pi / 8) ^ 2 =
      1 - Real.cos ((k : ℝ) * Real.pi / 8) ^ 2 :=
    Real.sin_sq ((k : ℝ) * Real.pi / 8)
  nlinarith [hcos2, hsq]

theorem diffEnergy8_mode_eq_four_sin_sq (k : Fin 8) :
    diffEnergy8 (dft8_mode k) =
      4 * (Real.sin ((k.val : ℝ) * Real.pi / 8)) ^ 2 := by
  rw [diffEnergy8_mode k]
  exact normSq_omega8_pow_sub_one k.val

theorem geometricWeight_eq_spectrum_mul_measure (k : Fin 8) (hk : ¬ k.val = 0) :
    GapWeight.geometricWeight k =
      (diffEnergy8 (dft8_mode k) / 4) *
        ResponseWeights.latticeWeight k.val := by
  rw [geometricWeight_eq_sin_mul_forced_measure k hk,
    diffEnergy8_mode_eq_four_sin_sq k]
  ring

structure SpectralForcingCert : Prop where
  trig_closure : ∀ k : ℕ, Complex.normSq (omega8 ^ k - 1) =
    4 * (Real.sin ((k : ℝ) * Real.pi / 8)) ^ 2
  spectrum_identity : ∀ k : Fin 8, diffEnergy8 (dft8_mode k) =
    4 * (Real.sin ((k.val : ℝ) * Real.pi / 8)) ^ 2
  factorization : ∀ k : Fin 8, ¬ k.val = 0 →
    GapWeight.geometricWeight k =
      (diffEnergy8 (dft8_mode k) / 4) *
        ResponseWeights.latticeWeight k.val

theorem SpectralForcingCert.verified_any : SpectralForcingCert where
  trig_closure := normSq_omega8_pow_sub_one
  spectrum_identity := diffEnergy8_mode_eq_four_sin_sq
  factorization := geometricWeight_eq_spectrum_mul_measure

end

end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
