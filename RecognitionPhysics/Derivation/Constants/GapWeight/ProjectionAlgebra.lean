import RecognitionPhysics.Derivation.Constants.GapWeight

namespace RecognitionPhysics.Derivation
namespace Constants
namespace GapWeight
namespace ProjectionAlgebra
open scoped BigOperators
open Real

lemma sin_sq_pi_div_8 : (Real.sin (π/8))^2 = (2 - Real.sqrt 2) / 4 := by
  rw [Real.sin_pi_div_eight, div_pow]
  have h : 0 ≤ 2 - Real.sqrt 2 := by
    have hsqrt : Real.sqrt 2 < 2 := by
      have h2pos : (0:ℝ) < 2 := by norm_num
      rw [Real.sqrt_lt' h2pos]
      norm_num
    linarith
  rw [sq_sqrt h]; ring

lemma sin_sq_pi_div_4 : (Real.sin (π/4))^2 = 1/2 := by
  rw [Real.sin_pi_div_four, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

lemma sin_sq_3pi_div_8 : (Real.sin (3*π/8))^2 = (2 + Real.sqrt 2) / 4 := by
  have h1 : Real.sin (3*π/8) = Real.cos (π/8) := by
    have : 3*π/8 = π/2 - π/8 := by ring
    rw [this, Real.sin_pi_div_two_sub]
  rw [h1, Real.cos_pi_div_eight, div_pow]
  have h : 0 ≤ 2 + Real.sqrt 2 := by positivity
  rw [sq_sqrt h]; ring

lemma sin_sq_pi_div_2 : (Real.sin (π/2))^2 = 1 := by
  rw [Real.sin_pi_div_two]; norm_num

lemma sin_sq_7pi_div_8 : (Real.sin (7*π/8))^2 = (2 - Real.sqrt 2) / 4 := by
  have h : Real.sin (7*π/8) = Real.sin (π/8) := by
    have : (7*π/8 : ℝ) = π - (π/8) := by ring
    simpa [this] using (Real.sin_pi_sub (π/8))

  have : (Real.sin (7*π/8))^2 = (Real.sin (π/8))^2 := by simpa [h]
  simpa [this] using sin_sq_pi_div_8

lemma sin_sq_6pi_div_8 : (Real.sin (6*π/8))^2 = 1/2 := by
  have h : Real.sin (6*π/8) = Real.sin (π/4) := by
    have : (6*π/8 : ℝ) = π - (π/4) := by ring
    simpa [this] using (Real.sin_pi_sub (π/4))
  have : (Real.sin (6*π/8))^2 = (Real.sin (π/4))^2 := by simpa [h]
  simpa [this] using sin_sq_pi_div_4

lemma sin_sq_5pi_div_8 : (Real.sin (5*π/8))^2 = (2 + Real.sqrt 2) / 4 := by
  have h : Real.sin (5*π/8) = Real.sin (3*π/8) := by
    have : (5*π/8 : ℝ) = π - (3*π/8) := by ring
    simpa [this] using (Real.sin_pi_sub (3*π/8))
  have : (Real.sin (5*π/8))^2 = (Real.sin (3*π/8))^2 := by simpa [h]
  simpa [this] using sin_sq_3pi_div_8

lemma cos_multiples_of_pi_div_4 :
    Real.cos (0 * Real.pi / 4) = 1 ∧
    Real.cos (1 * Real.pi / 4) = Real.sqrt 2 / 2 ∧
    Real.cos (2 * Real.pi / 4) = 0 ∧
    Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) ∧
    Real.cos (4 * Real.pi / 4) = -1 ∧
    Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) ∧
    Real.cos (6 * Real.pi / 4) = 0 ∧
    Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  constructor; · simp [Real.cos_zero]
  constructor; · rw [show 1 * Real.pi / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four]
  constructor; · rw [show 2 * Real.pi / 4 = Real.pi / 2 by ring, Real.cos_pi_div_two]
  constructor; · rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
  constructor; · rw [show 4 * Real.pi / 4 = Real.pi by ring, Real.cos_pi]
  constructor; · rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_four]
  constructor; · rw [show 6 * Real.pi / 4 = 3 * Real.pi / 2 by ring, show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two]; ring
  · rw [show 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub, Real.cos_pi_div_four]

lemma phi16_sub_one_factored :
    phi ^ 16 - 1 = (phi ^ 8 - 1) * (phi ^ 8 + 1) := by ring

lemma phi8_fibonacci : phi^8 = 21 * phi + 13 := phi_eighth_eq

lemma phi8_sub_one : phi^8 - 1 = 21 * phi + 12 := by
  have h := phi8_fibonacci; linarith

lemma phi8_add_one : phi^8 + 1 = 21 * phi + 14 := by
  have h := phi8_fibonacci; linarith

lemma phi_ne_zero : (phi : ℝ) ≠ 0 := ne_of_gt phi_pos

lemma phi_neg1 : phi ^ (-1 : ℤ) = phi - 1 := by
  have hmul : phi * (phi - 1) = 1 := by
    calc
      phi * (phi - 1) = phi^2 - phi := by ring
      _ = (phi + 1) - phi := by simpa [phi_sq_eq]
      _ = 1 := by ring

  have hinv : (phi : ℝ)⁻¹ = phi - 1 := by
    have h := congrArg (fun x => (phi : ℝ)⁻¹ * x) hmul

    have : phi - 1 = (phi : ℝ)⁻¹ := by
      simpa [mul_assoc, phi_ne_zero] using h
    exact this.symm
  calc
    phi ^ (-1 : ℤ) = (phi : ℝ)⁻¹ := by simpa using (zpow_neg_one (phi : ℝ))
    _ = phi - 1 := hinv

lemma phi_neg2 : phi ^ (-2 : ℤ) = 2 - phi := by
  have hz : phi ^ (-2 : ℤ) = phi ^ (-1 : ℤ) * phi ^ (-1 : ℤ) := by

    simpa using (zpow_add₀ (Constants.phi_ne_zero) (-1 : ℤ) (-1 : ℤ))
  rw [hz, phi_neg1]
  calc
    (phi - 1) * (phi - 1) = phi^2 - 2 * phi + 1 := by ring
    _ = (phi + 1) - 2 * phi + 1 := by simpa [phi_sq_eq]
    _ = 2 - phi := by ring

lemma phi_neg3 : phi ^ (-3 : ℤ) = 2 * phi - 3 := by
  have hz : phi ^ (-3 : ℤ) = phi ^ (-2 : ℤ) * phi ^ (-1 : ℤ) := by
    simpa using (zpow_add₀ (Constants.phi_ne_zero) (-2 : ℤ) (-1 : ℤ))
  rw [hz, phi_neg2, phi_neg1]
  calc
    (2 - phi) * (phi - 1) = 2 * phi - 3 := by

      have : (2 - phi) * (phi - 1) = -phi^2 + 3 * phi - 2 := by ring
      rw [this, phi_sq_eq]
      ring

lemma phi_neg4 : phi ^ (-4 : ℤ) = 5 - 3 * phi := by
  have hz : phi ^ (-4 : ℤ) = phi ^ (-2 : ℤ) * phi ^ (-2 : ℤ) := by
    simpa using (zpow_add₀ (Constants.phi_ne_zero) (-2 : ℤ) (-2 : ℤ))
  rw [hz, phi_neg2]
  calc
    (2 - phi) * (2 - phi) = phi^2 - 4 * phi + 4 := by ring
    _ = (phi + 1) - 4 * phi + 4 := by simpa [phi_sq_eq]
    _ = 5 - 3 * phi := by ring

lemma phi_neg5 : phi ^ (-5 : ℤ) = 5 * phi - 8 := by
  have hz : phi ^ (-5 : ℤ) = phi ^ (-4 : ℤ) * phi ^ (-1 : ℤ) := by
    simpa using (zpow_add₀ (Constants.phi_ne_zero) (-4 : ℤ) (-1 : ℤ))
  rw [hz, phi_neg4, phi_neg1]
  calc
    (5 - 3 * phi) * (phi - 1) = 5 * phi - 8 := by
      have : (5 - 3 * phi) * (phi - 1) = -3 * phi^2 + 8 * phi - 5 := by ring
      rw [this, phi_sq_eq]
      ring

lemma phi_neg6 : phi ^ (-6 : ℤ) = 13 - 8 * phi := by
  have hz : phi ^ (-6 : ℤ) = phi ^ (-3 : ℤ) * phi ^ (-3 : ℤ) := by
    simpa using (zpow_add₀ (Constants.phi_ne_zero) (-3 : ℤ) (-3 : ℤ))
  rw [hz, phi_neg3]
  calc
    (2 * phi - 3) * (2 * phi - 3) = 4 * phi^2 - 12 * phi + 9 := by ring
    _ = 4 * (phi + 1) - 12 * phi + 9 := by simpa [phi_sq_eq]
    _ = 13 - 8 * phi := by ring

lemma phi_neg7 : phi ^ (-7 : ℤ) = 13 * phi - 21 := by
  have hz : phi ^ (-7 : ℤ) = phi ^ (-6 : ℤ) * phi ^ (-1 : ℤ) := by
    simpa using (zpow_add₀ (Constants.phi_ne_zero) (-6 : ℤ) (-1 : ℤ))
  rw [hz, phi_neg6, phi_neg1]
  calc
    (13 - 8 * phi) * (phi - 1) = 13 * phi - 21 := by
      have : (13 - 8 * phi) * (phi - 1) = -8 * phi^2 + 21 * phi - 13 := by ring
      rw [this, phi_sq_eq]
      ring

lemma denom1_pos : 2 + (1 - Real.sqrt 2) * phi > 0 := by

  have h1 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hsqrt2_pos : Real.sqrt 2 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_pos : Real.sqrt 5 > 0 := Real.sqrt_pos.mpr (by norm_num)
  have hphi := one_lt_phi
  have hphi_pos := phi_pos

  have hsqrt2_bound : Real.sqrt 2 < 1.5 := by nlinarith [sq_nonneg (Real.sqrt 2 - 1.5)]
  have hsqrt5_bound : Real.sqrt 5 < 2.3 := by nlinarith [sq_nonneg (Real.sqrt 5 - 2.3)]

  have hphi_bound : phi < 1.65 := by unfold phi; linarith
  nlinarith

lemma denom2_pos : phi + 2 > 0 := by linarith [phi_pos]

lemma denom3_pos : 2 + (1 + Real.sqrt 2) * phi > 0 := by
  have := phi_pos
  have := Real.sqrt_nonneg 2
  nlinarith

lemma denom4_pos : 3 * phi + 2 > 0 := by linarith [phi_pos]

lemma denom5_pos : phi ^ 8 + 1 > 0 := by
  have h := phi8_fibonacci
  have := one_lt_phi
  nlinarith

noncomputable def projection_sum : ℝ :=
  (2 - Real.sqrt 2) * (7 * phi - 11) / (2 * (2 + (1 - Real.sqrt 2) * phi)) +
  3 * (5 - 3 * phi) / (2 * (phi + 2)) +
  (2 + Real.sqrt 2) * (7 * phi - 11) / (4 * (2 + (1 + Real.sqrt 2) * phi)) +
  (5 - 3 * phi) / (3 * phi + 2)

noncomputable abbrev D1 : ℝ := 2 + (1 - Real.sqrt 2) * phi
noncomputable abbrev D2 : ℝ := phi + 2
noncomputable abbrev D3 : ℝ := 2 + (1 + Real.sqrt 2) * phi
noncomputable abbrev D4 : ℝ := 3 * phi + 2

lemma w8_from_eight_tick_canonical :
    (348 + 210 * Real.sqrt 2 - (204 + 130 * Real.sqrt 2) * phi) / 7 =
    (246 + 145 * Real.sqrt 2 - 102 * Real.sqrt 5 - 65 * Real.sqrt 10) / 7 := by
  unfold phi
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h10 : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
    rw [← Real.sqrt_mul (by norm_num : (2 : ℝ) ≥ 0) 5]
    norm_num
  rw [h10]

  have h7 : (7 : ℝ) ≠ 0 := by norm_num
  have h5' : Real.sqrt 5 ^ 2 = 5 := by rw [sq, h5]
  field_simp [h7]
  linarith [h5']

noncomputable def w8_canonical_form : ℝ :=
  (246 + 145 * Real.sqrt 2 - 102 * Real.sqrt 5 - 65 * Real.sqrt 10) / 7

theorem lhs_eq_canonical_proof :
    8 * (phi ^ 8 - 1) * projection_sum * phi / (phi ^ 8 + 1) = w8_canonical_form := by

  have hD1 : (2 + (1 - Real.sqrt 2) * phi) ≠ 0 := ne_of_gt denom1_pos
  have hD2 : (phi + 2) ≠ 0 := ne_of_gt denom2_pos
  have hD3 : (2 + (1 + Real.sqrt 2) * phi) ≠ 0 := ne_of_gt denom3_pos
  have hD4 : (3 * phi + 2) ≠ 0 := ne_of_gt denom4_pos
  have hphi8_add : (21 * phi + 14) ≠ 0 := by
    have : 0 < 21 * phi + 14 := by nlinarith [phi_pos]
    exact ne_of_gt this
  have h7 : (7 : ℝ) ≠ 0 := by norm_num

  have hs2 : (Real.sqrt 2) * (Real.sqrt 2) = 2 := Real.mul_self_sqrt (by norm_num)
  have hs2_pow : (Real.sqrt 2) ^ 2 = 2 := by rw [sq]; exact hs2

  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have h4 : (4 : ℝ) ≠ 0 := by norm_num
  have h2D1 : (2 : ℝ) * (2 + (1 - Real.sqrt 2) * phi) ≠ 0 := mul_ne_zero h2 hD1
  have h2D2 : (2 : ℝ) * (phi + 2) ≠ 0 := mul_ne_zero h2 hD2
  have h4D3 : (4 : ℝ) * (2 + (1 + Real.sqrt 2) * phi) ≠ 0 := mul_ne_zero h4 hD3

  have hT1 :
      (2 - Real.sqrt 2) * (7 * phi - 11) /
        (2 * (2 + (1 - Real.sqrt 2) * phi)) *
        (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
          (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2)) =
        2 * (phi + 2) * (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2) *
          ((2 - Real.sqrt 2) * (7 * phi - 11)) := by
    rw [div_mul_eq_mul_div, div_eq_iff h2D1]; ring
  have hT2 :
      3 * (5 - 3 * phi) / (2 * (phi + 2)) *
        (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
          (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2)) =
        2 * (2 + (1 - Real.sqrt 2) * phi) * (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2) *
          (3 * (5 - 3 * phi)) := by
    rw [div_mul_eq_mul_div, div_eq_iff h2D2]; ring
  have hT3 :
      (2 + Real.sqrt 2) * (7 * phi - 11) /
        (4 * (2 + (1 + Real.sqrt 2) * phi)) *
        (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
          (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2)) =
        (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) * (3 * phi + 2) *
          ((2 + Real.sqrt 2) * (7 * phi - 11)) := by
    rw [div_mul_eq_mul_div, div_eq_iff h4D3]; ring
  have hT4 :
      (5 - 3 * phi) / (3 * phi + 2) *
        (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
          (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2)) =
        4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
          (2 + (1 + Real.sqrt 2) * phi) * (5 - 3 * phi) := by
    rw [div_mul_eq_mul_div, div_eq_iff hD4]; ring
  have hps : projection_sum *
      (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
        (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2)) =
      3 * phi^4 * (Real.sqrt 2)^2 + 21 * phi^4 * Real.sqrt 2 + 60 * phi^4
      - 119 * phi^3 * (Real.sqrt 2)^2 - 19 * phi^3 * Real.sqrt 2 + 176 * phi^3
      + 80 * phi^2 * (Real.sqrt 2)^2 - 106 * phi^2 * Real.sqrt 2 - 48 * phi^2
      + 132 * phi * (Real.sqrt 2)^2 + 76 * phi * Real.sqrt 2 - 384 * phi
      + 88 * Real.sqrt 2 - 128 := by
    unfold projection_sum
    rw [add_mul, add_mul, add_mul, hT1, hT2, hT3, hT4]
    ring

  unfold w8_canonical_form
  rw [← w8_from_eight_tick_canonical]
  rw [phi8_sub_one, phi8_add_one]

  rw [div_eq_div_iff hphi8_add h7]

  have h_coeff : (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
      (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2)) ≠ 0 := by
    have : 0 < 4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
            (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2) := by
      have h0 : (0 : ℝ) < 4 := by norm_num
      exact mul_pos (mul_pos (mul_pos (mul_pos h0 denom1_pos) denom2_pos)
        denom3_pos) denom4_pos
    exact ne_of_gt this

  have key : 8 * (21 * phi + 12) * projection_sum * phi * 7 *
      (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
        (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2)) =
      (348 + 210 * Real.sqrt 2 - (204 + 130 * Real.sqrt 2) * phi) *
        (21 * phi + 14) *
        (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
          (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2)) := by

    have rearrange : 8 * (21 * phi + 12) * projection_sum * phi * 7 *
        (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
          (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2)) =
        8 * (21 * phi + 12) * (projection_sum *
          (4 * (2 + (1 - Real.sqrt 2) * phi) * (phi + 2) *
            (2 + (1 + Real.sqrt 2) * phi) * (3 * phi + 2))) * phi * 7 := by ring
    rw [rearrange, hps]

    linear_combination (norm := ring)
      (-32760 * phi^4 * (Real.sqrt 2)^3 - 47880 * phi^4 * (Real.sqrt 2)^2
       + 57456 * phi^4 * Real.sqrt 2 + 121968 * phi^4
       - 89040 * phi^3 * (Real.sqrt 2)^3 - 269472 * phi^3 * (Real.sqrt 2)^2
       + 236544 * phi^3 * Real.sqrt 2 + 658560 * phi^3
       - 47320 * phi^2 * (Real.sqrt 2)^3 - 170856 * phi^2 * (Real.sqrt 2)^2
       + 438256 * phi^2 * Real.sqrt 2 + 1250256 * phi^2
       - 840 * phi * (Real.sqrt 2)^3 - 4200 * phi * (Real.sqrt 2)^2
       + 484624 * phi * Real.sqrt 2 + 1002960 * phi
       - 1120 * (Real.sqrt 2)^3 - 8400 * (Real.sqrt 2)^2
       + 190400 * Real.sqrt 2 + 328608) * phi_sq_eq +
      (-1960 * phi * Real.sqrt 2 - 12600 * phi - 1120 * Real.sqrt 2 - 8400) * hs2_pow

  exact mul_right_cancel₀ h_coeff key

lemma lhs_eq_canonical :
    8 * (phi ^ 8 - 1) * projection_sum * phi / (phi ^ 8 + 1) = w8_canonical_form :=
  lhs_eq_canonical_proof

lemma rhs_eq_canonical :
    (348 + 210 * Real.sqrt 2 - (204 + 130 * Real.sqrt 2) * phi) / 7 = w8_canonical_form := by
  unfold w8_canonical_form
  exact w8_from_eight_tick_canonical

theorem w8_projection_polynomial_identity :
    8 * (phi ^ 8 - 1) * projection_sum * phi / (phi ^ 8 + 1) =
    (348 + 210 * Real.sqrt 2 - (204 + 130 * Real.sqrt 2) * phi) / 7 := by
  rw [lhs_eq_canonical, rhs_eq_canonical]

end ProjectionAlgebra
end GapWeight
end Constants
end RecognitionPhysics.Derivation
