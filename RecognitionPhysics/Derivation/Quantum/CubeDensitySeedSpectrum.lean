import Mathlib

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeDensitySeedSpectrum

def seedEigenvalue : ℂ := (-3 + Complex.I * (Real.sqrt 7 : ℝ)) / 4

theorem negThreeHalves_not_integral_rat : ¬ IsIntegral ℤ (-3 / 2 : ℚ) := by
  intro h
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h
  have hcast : (z : ℚ) = -3 / 2 := by simpa using hz
  have htwice : (2 : ℚ) * (z : ℚ) = -3 := by rw [hcast]; norm_num
  have hInt : (2 : ℤ) * z = -3 := by exact_mod_cast htwice
  omega

theorem integral_of_positive_power_one {z : ℂ} {k : ℕ}
    (hk : 0 < k) (hz : z ^ k = 1) : IsIntegral ℤ z := by
  apply IsIntegral.of_pow hk
  rw [hz]
  exact isIntegral_one

theorem integral_conjugate_sum_of_power_one {z : ℂ} {k : ℕ}
    (hk : 0 < k) (hz : z ^ k = 1) : IsIntegral ℤ (z + star z) := by
  have hc : (star z) ^ k = 1 := by rw [← star_pow, hz, star_one]
  exact (integral_of_positive_power_one hk hz).add
    (integral_of_positive_power_one hk hc)

theorem negThreeHalves_not_integral_complex : ¬ IsIntegral ℤ (-3 / 2 : ℂ) := by
  intro h
  apply negThreeHalves_not_integral_rat
  apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
  simpa using h

theorem seedEigenvalue_conjugate_sum :
    seedEigenvalue + star seedEigenvalue = (-3 / 2 : ℂ) := by
  simp [seedEigenvalue, Complex.star_def]
  ring

theorem seedEigenvalue_not_power_one {k : ℕ} (hk : 0 < k) :
    seedEigenvalue ^ k ≠ 1 := by
  intro h
  have hint := integral_conjugate_sum_of_power_one hk h
  rw [seedEigenvalue_conjugate_sum] at hint
  exact negThreeHalves_not_integral_complex hint

def SeedEigenvalueQuadratic : Prop :=
  seedEigenvalue ^ 2 + (3 / 2 : ℂ) * seedEigenvalue + 1 = 0

def SeedEigenvalueInfiniteOrder : Prop :=
  ∀ k : ℕ, 0 < k → seedEigenvalue ^ k ≠ 1

theorem seedEigenvalueInfiniteOrder : SeedEigenvalueInfiniteOrder := by
  intro k hk
  exact seedEigenvalue_not_power_one hk

end RecognitionPhysics.Derivation.Quantum.CubeDensitySeedSpectrum
