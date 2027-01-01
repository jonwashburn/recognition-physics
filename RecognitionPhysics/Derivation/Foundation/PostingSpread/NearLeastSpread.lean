import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.HeldCeiling

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

variable {n : ℕ}

theorem energy_ge_hop_and_spring {ħ m ω ℓ : ℝ} (hm : 0 < m) (hℓ : 0 < ℓ) (c : ℝ) {ψ : Fin (n + 1) → ℂ}
    (hψ : count ψ = 1) (hl : ψ (Fin.last n) = 0) :
    ħ ^ 2 / (m * ℓ ^ 2) * (1 - ‖shiftRead ψ‖) + m * ω ^ 2 * ℓ ^ 2 / 2 * placeSpread ψ ≤ heldEnergy ħ m ω ℓ c ψ := by
  unfold heldEnergy
  rw [hopCost_eq hψ hl]
  have hre : (shiftRead ψ).re ≤ ‖shiftRead ψ‖ := Complex.re_le_norm _
  have hb : 0 ≤ m * ω ^ 2 * ℓ ^ 2 / 2 := by positivity
  have hS := mul_le_mul_of_nonneg_left (spreadAbout_ge hψ c) hb
  have ha : 0 ≤ ħ ^ 2 / (m * ℓ ^ 2) := by positivity
  have h1 : ħ ^ 2 / (2 * m * ℓ ^ 2) * (2 * (1 - (shiftRead ψ).re)) = ħ ^ 2 / (m * ℓ ^ 2) * (1 - (shiftRead ψ).re) := by
    field_simp
  have h2 : ħ ^ 2 / (m * ℓ ^ 2) * (1 - ‖shiftRead ψ‖) ≤ ħ ^ 2 / (m * ℓ ^ 2) * (1 - (shiftRead ψ).re) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  linarith

theorem near_least_spread {ħ m ω ℓ δ : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hℓ : 0 < ℓ) (hδ : 0 ≤ δ)
    (ht0 : 0 ≤ 1 - m * ω * ℓ ^ 2 / (2 * ħ) * (1 + δ)) (c : ℝ) {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1)
    (hl : ψ (Fin.last n) = 0) (hE : heldEnergy ħ m ω ℓ c ψ ≤ ħ * ω / 2 * (1 + δ)) :
    (placeSpread ψ / (ħ / (2 * m * ω * ℓ ^ 2)) - (1 + δ)) ^ 2 ≤
      (1 + δ) ^ 2 - (1 - m * ω * ℓ ^ 2 / (2 * ħ) * (1 + δ)) ^ 2 := by
  set E := heldEnergy ħ m ω ℓ c ψ
  set t := ‖shiftRead ψ‖
  set X := placeSpread ψ
  set a := ħ ^ 2 / (m * ℓ ^ 2) with ha_def
  set b := m * ω ^ 2 * ℓ ^ 2 / 2 with hb_def
  set s := ħ * ω / 2 with hs_def
  set S := s * (1 + δ)
  set t0 := 1 - m * ω * ℓ ^ 2 / (2 * ħ) * (1 + δ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hs : 0 < s := by positivity
  have hX : 0 ≤ X := placeSpread_nonneg ψ
  have ht : 0 ≤ t := norm_nonneg _
  have ht1 : t < 1 := shiftRead_lt_one hψ
  have hlaw : t ^ 2 ≤ 4 * X * (1 - t ^ 2) := spread_law hψ
  have hEab : a * (1 - t) + b * X ≤ E := energy_ge_hop_and_spring hm hℓ c hψ hl

  have hSa : S / a = m * ω * ℓ ^ 2 / (2 * ħ) * (1 + δ) := by
    simp only [S, s, a]; field_simp
  have htt0 : t0 ≤ t := by
    have h1 : a * (1 - t) ≤ S := by nlinarith
    have h2 : 1 - t ≤ S / a := by rw [le_div_iff₀ ha]; linarith
    simp only [t0]; rw [← hSa]; linarith

  have h8 : t0 ^ 2 ≤ 8 * X * (1 - t) := by
    have : t0 ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht0 htt0 2
    nlinarith

  have hquad : b * X ^ 2 - S * X + a * t0 ^ 2 / 8 ≤ 0 := by
    have h1 : (a * (1 - t) + b * X) * X ≤ S * X := mul_le_mul_of_nonneg_right (hEab.trans hE) hX
    have h2 : a * t0 ^ 2 / 8 ≤ a * (1 - t) * X := by nlinarith
    nlinarith

  have hsq : (2 * b * X - S) ^ 2 ≤ S ^ 2 - a * b * t0 ^ 2 / 2 := by nlinarith
  have hab : a * b = 2 * s ^ 2 := by simp only [a, b, s]; field_simp
  have hX0 : ħ / (2 * m * ω * ℓ ^ 2) = s / (2 * b) := by simp only [s, b]; field_simp
  rw [hX0]
  have e1 : X / (s / (2 * b)) - (1 + δ) = (2 * b * X - S) / s := by
    simp only [S]; field_simp
  rw [e1, div_pow, div_le_iff₀ (by positivity)]
  have e2 : ((1 + δ) ^ 2 - t0 ^ 2) * s ^ 2 = S ^ 2 - a * b * t0 ^ 2 / 2 := by
    rw [hab]; simp only [S]; ring
  rw [e2]
  exact hsq

theorem least_spread_two_sided {ħ m ω ℓ : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hℓ : 0 < ℓ)
    (hsmall : m * ω * ℓ ^ 2 / (2 * ħ) * (1 + m * ω * ℓ ^ 2 / (4 * ħ)) ≤ 1) (c : ℝ) {ψ : Fin (n + 1) → ℂ}
    (hψ : count ψ = 1) (hl : ψ (Fin.last n) = 0) (hE : heldEnergy ħ m ω ℓ c ψ ≤ ħ * ω / 2 + m * ω ^ 2 * ℓ ^ 2 / 8) :
    (placeSpread ψ / (ħ / (2 * m * ω * ℓ ^ 2)) - (1 + m * ω * ℓ ^ 2 / (4 * ħ))) ^ 2 ≤
      (1 + m * ω * ℓ ^ 2 / (4 * ħ)) ^ 2 - (1 - m * ω * ℓ ^ 2 / (2 * ħ) * (1 + m * ω * ℓ ^ 2 / (4 * ħ))) ^ 2 := by
  have hδ : 0 ≤ m * ω * ℓ ^ 2 / (4 * ħ) := by positivity
  have hE' : heldEnergy ħ m ω ℓ c ψ ≤ ħ * ω / 2 * (1 + m * ω * ℓ ^ 2 / (4 * ħ)) := by
    have : ħ * ω / 2 * (1 + m * ω * ℓ ^ 2 / (4 * ħ)) = ħ * ω / 2 + m * ω ^ 2 * ℓ ^ 2 / 8 := by
      field_simp; ring
    rw [this]; exact hE
  exact near_least_spread hħ hm hω hℓ hδ (by linarith) c hψ hl hE'

end RecognitionPhysics.Derivation.Foundation.PostingSpread
