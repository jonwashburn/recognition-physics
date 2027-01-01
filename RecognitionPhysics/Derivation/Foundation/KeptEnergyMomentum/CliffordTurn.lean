import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

variable {R : Type*} [Ring R] [Algebra ℂ R]

theorem clifford_turn (a b c : R) (sac sbc : ℂ)
    (hca : c * a = sac • (1 : R) - a * c) (hcb : c * b = sbc • (1 : R) - b * c) :
    a * c * b - b * c * a + (1 / 2 : ℂ) • (c * (a * b - b * a) + (a * b - b * a) * c) = 0 := by
  have hbc : b * c = sbc • (1 : R) - c * b := by rw [hcb]; abel
  have hac : a * c = sac • (1 : R) - c * a := by rw [hca]; abel
  have e1 : c * (a * b) = sac • b - a * c * b := by
    rw [← mul_assoc, hca, sub_mul, smul_mul_assoc, one_mul]
  have e2 : c * (b * a) = sbc • a - b * c * a := by
    rw [← mul_assoc, hcb, sub_mul, smul_mul_assoc, one_mul]
  have e3 : a * b * c = sbc • a - a * c * b := by
    rw [mul_assoc, hbc, mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
  have e4 : b * a * c = sac • b - b * c * a := by
    rw [mul_assoc, hac, mul_sub, mul_smul_comm, mul_one, ← mul_assoc]
  rw [mul_sub, sub_mul, e1, e2, e3, e4]
  module

theorem shell_derivative (w a cμ : ℂ) (G Gμ : R) (h : G * Gμ = cμ • (1 : R) - Gμ * G) :
    (a • (1 : R) + Gμ) * (w • (1 : R) - G) + (w • (1 : R) + G) * (a • (1 : R) - Gμ) =
      (2 * a * w - cμ) • (1 : R) := by
  simp only [mul_sub, sub_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, h]
  module

theorem turning_failure_in_ideal (w aμ aν cμ cν : ℂ) (G Gμ Gν : R)
    (hμ : G * Gμ = cμ • (1 : R) - Gμ * G) (hν : G * Gν = cν • (1 : R) - Gν * G) :
    let L := w • (1 : R) + G
    let dLμ := aμ • (1 : R) + Gμ
    let dLν := aν • (1 : R) + Gν
    let dLtμ := aμ • (1 : R) - Gμ
    let dLtν := aν • (1 : R) - Gν
    let S := (1 / 2 : ℂ) • (Gμ * Gν - Gν * Gμ)
    let A := (dLtμ * dLν - dLtν * dLμ) - aμ • Gν + aν • Gμ + S
    let B := aμ • Gν - aν • Gμ + S
    (2 * aμ * w - cμ) • dLν - (2 * aν * w - cν) • dLμ = L * A + B * L := by
  intro L dLμ dLν dLtμ dLtν S A B
  have hμx : ∀ x : R, G * (Gμ * x) = cμ • x - Gμ * (G * x) := by
    intro x; rw [← mul_assoc, hμ, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
  have hνx : ∀ x : R, G * (Gν * x) = cν • x - Gν * (G * x) := by
    intro x; rw [← mul_assoc, hν, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
  simp only [L, dLμ, dLν, dLtμ, dLtν, S, A, B, mul_sub, sub_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, smul_smul, mul_assoc, hμ, hν, hμx, hνx, smul_sub, smul_add]
  module

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
