import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.HeldSpread

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

variable {n : ℕ}

theorem hop_part_ge {ħ m ω ℓ : ℝ} (hm : 0 < m) (hℓ : 0 < ℓ) (c : ℝ) {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1)
    (hl : ψ (Fin.last n) = 0) :
    ħ ^ 2 / (m * ℓ ^ 2) * (1 - ‖shiftRead ψ‖) ≤ heldEnergy ħ m ω ℓ c ψ := by
  unfold heldEnergy
  rw [hopCost_eq hψ hl]
  have hre : (shiftRead ψ).re ≤ ‖shiftRead ψ‖ := Complex.re_le_norm _
  have hS : 0 ≤ spreadAbout ψ c := by
    have := spreadAbout_ge hψ c
    linarith [placeSpread_nonneg ψ]
  have hb : 0 ≤ m * ω ^ 2 * ℓ ^ 2 / 2 * spreadAbout ψ c := by positivity
  have ha : 0 ≤ ħ ^ 2 / (m * ℓ ^ 2) := by positivity
  have h1 : ħ ^ 2 / (2 * m * ℓ ^ 2) * (2 * (1 - (shiftRead ψ).re)) = ħ ^ 2 / (m * ℓ ^ 2) * (1 - (shiftRead ψ).re) := by
    field_simp
  have h2 : ħ ^ 2 / (m * ℓ ^ 2) * (1 - ‖shiftRead ψ‖) ≤ ħ ^ 2 / (m * ℓ ^ 2) * (1 - (shiftRead ψ).re) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  linarith

theorem held_floor {ħ m ω ℓ : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hℓ : 0 < ℓ) (c : ℝ)
    {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) (hl : ψ (Fin.last n) = 0) :
    ħ * ω / 2 * (2 * ħ / (2 * ħ + m * ω * ℓ ^ 2)) ≤ heldEnergy ħ m ω ℓ c ψ := by
  set E := heldEnergy ħ m ω ℓ c ψ
  set t := ‖shiftRead ψ‖
  set a := ħ ^ 2 / (m * ℓ ^ 2)
  set s := ħ * ω / 2
  have h1 : t * s ≤ E := held_energy_ge_on_cells hħ hm hω hℓ c hψ hl
  have h2 : a * (1 - t) ≤ E := hop_part_ge hm hℓ c hψ hl
  have ha : 0 < a := by positivity
  have hs : 0 < s := by positivity

  have key : a * s ≤ (a + s) * E := by nlinarith [mul_le_mul_of_nonneg_left h1 ha.le, mul_le_mul_of_nonneg_left h2 hs.le]
  have hform : s * (2 * ħ / (2 * ħ + m * ω * ℓ ^ 2)) = a * s / (a + s) := by
    simp only [a, s]
    field_simp
  rw [hform, div_le_iff₀ (by positivity)]
  linarith

theorem floor_share {ħ m ω ℓ : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) :
    1 - 2 * ħ / (2 * ħ + m * ω * ℓ ^ 2) = ℓ ^ 2 / (4 * (ħ / (2 * m * ω)) + ℓ ^ 2) := by
  have h1 : 0 < 2 * ħ + m * ω * ℓ ^ 2 := by positivity
  have h2 : 0 < 4 * (ħ / (2 * m * ω)) + ℓ ^ 2 := by positivity
  field_simp
  ring

end RecognitionPhysics.Derivation.Foundation.PostingSpread
