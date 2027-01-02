import RecognitionPhysics.Derivation.Constants.UnitCalibration

namespace RecognitionPhysics.Derivation.Constants.GravitationalRatio

noncomputable section

open IntegralUnitTests UnitTable UnitEquivalence UnitCalibration Dimensions

/-- Row order is speed, action, gravitational constant and mass. -/
def quartet : Fin 4 → Dimension := ![dim_c, dim_hbar, dim_G, dim_M]

def gravity : Fin 4 → ℤ := ![-1, -1, 1, 2]

def speed : Fin 4 → ℤ := ![1, 0, 0, 0]

theorem gravity_value (x : Positive (Fin 4)) :
    monomial gravity x = (x 2).val * (x 3).val ^ 2 / ((x 1).val * (x 0).val) := by
  simp [monomial, gravity, Fin.prod_univ_succ, div_eq_mul_inv, zpow_ofNat]
  ring

theorem speed_value (x : Positive (Fin 4)) : monomial speed x = (x 0).val := by
  simp [monomial, speed, Fin.prod_univ_succ]

theorem free_kernel (z : Fin 4 → ℤ) :
    Balanced (free ∘ quartet) z ↔
      z 0 = -z 2 ∧ z 1 = -z 2 ∧ z 3 = 2 * z 2 := by
  rw [free_balance]
  simp [quartet, dim_c, dim_hbar, dim_G, dim_M, Fin.sum_univ_succ]
  omega

theorem fixed_kernel (z : Fin 4 → ℤ) :
    Balanced (fixed ∘ quartet) z ↔ z 1 = -z 2 ∧ z 3 = 2 * z 2 := by
  rw [fixed_balance]
  simp [quartet, dim_c, dim_hbar, dim_G, dim_M, Fin.sum_univ_succ]
  omega

theorem split_test (z : Fin 4 → ℤ) (h : z 1 = -z 2 ∧ z 3 = 2 * z 2) (v : Fin 4 → ℝ) :
    test z v = ((z 0 : ℝ) + z 2) * test speed v + z 2 * test gravity v := by
  simp [test, speed, gravity, Fin.sum_univ_succ, h.1, h.2]
  ring

/-- Under independent changes of length, time and mass this single number is complete. -/
theorem free_quartet (x y : Positive (Fin 4)) :
    Equivalent (free ∘ quartet) x y ↔ monomial gravity x = monomial gravity y := by
  rw [equivalent_iff_all]
  constructor
  · exact fun h => h gravity ((free_kernel _).2 (by decide))
  · intro h z hz
    obtain ⟨hc, he⟩ := (free_kernel z).1 hz
    rw [← test_diff] at h ⊢
    rw [split_test z he, h, hc]
    simp

/-- The speed entry is an additional invariant once the speed convention is fixed. -/
theorem fixed_quartet (x y : Positive (Fin 4)) :
    Equivalent (fixed ∘ quartet) x y ↔
      (x 0).val = (y 0).val ∧ monomial gravity x = monomial gravity y := by
  rw [← speed_value x, ← speed_value y, equivalent_iff_all]
  constructor
  · exact fun h => ⟨h speed ((fixed_kernel _).2 (by decide)),
      h gravity ((fixed_kernel _).2 (by decide))⟩
  · rintro ⟨hc, hg⟩ z hz
    rw [← test_diff] at hc hg ⊢
    rw [split_test z ((fixed_kernel z).1 hz), hc, hg]
    simp

end

end RecognitionPhysics.Derivation.Constants.GravitationalRatio
