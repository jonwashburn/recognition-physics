import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.ShiftAndPlace

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open ComplexConjugate

variable {n : ℕ}

noncomputable def hopCost (ψ : Fin (n + 1) → ℂ) : ℝ := ∑ i, ‖ψ i - shift ψ i‖ ^ 2

noncomputable def spreadAbout (ψ : Fin (n + 1) → ℂ) (c : ℝ) : ℝ := ∑ i, (place i - c) ^ 2 * ‖ψ i‖ ^ 2

theorem count_shift_eq (ψ : Fin (n + 1) → ℂ) : count (shift ψ) = count ψ - ‖ψ (Fin.last n)‖ ^ 2 := by
  unfold count
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun i => ‖ψ i‖ ^ 2)]
  simp only [shift_zero, shift_succ, norm_zero]
  ring

theorem hopCost_eq {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) (hl : ψ (Fin.last n) = 0) :
    hopCost ψ = 2 * (1 - (shiftRead ψ).re) := by
  have hpt : ∀ i, ‖ψ i - shift ψ i‖ ^ 2 = ‖ψ i‖ ^ 2 + ‖shift ψ i‖ ^ 2 - 2 * (conj (ψ i) * shift ψ i).re := by
    intro i
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    have : (ψ i * conj (shift ψ i)).re = (conj (ψ i) * shift ψ i).re := by
      rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]
    rw [this]
  have hc := count_shift_eq ψ
  rw [hl, norm_zero] at hc
  unfold hopCost
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (∑ i, ‖ψ i‖ ^ 2) = 1 := hψ
  have h2 : (∑ i, ‖shift ψ i‖ ^ 2) = 1 := by
    have : count (shift ψ) = 1 := by rw [hc, hψ]; ring
    exact this
  have h3 : (∑ i, (conj (ψ i) * shift ψ i).re) = (shiftRead ψ).re := by
    unfold shiftRead ip; rw [Complex.re_sum]
  rw [h1, h2, h3]
  ring

theorem shiftRead_lt_one {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) : ‖shiftRead ψ‖ < 1 := by
  have hle := norm_shiftRead_le_one hψ
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · have hl := spread_law hψ
    rw [h] at hl
    norm_num at hl

theorem placeSpread_nonneg (ψ : Fin (n + 1) → ℂ) : 0 ≤ placeSpread ψ := by
  rw [← count_centred]; exact count_nonneg _

theorem spreadAbout_ge {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) (c : ℝ) : placeSpread ψ ≤ spreadAbout ψ c := by
  have h : spreadAbout ψ c = placeSpread ψ + (meanPlace ψ - c) ^ 2 := by
    unfold spreadAbout placeSpread
    have h1 : (∑ i, ‖ψ i‖ ^ 2) = 1 := hψ
    have hm : meanPlace ψ = ∑ i, place i * ‖ψ i‖ ^ 2 := rfl
    have hexp : ∀ i, (place i - c) ^ 2 * ‖ψ i‖ ^ 2 = (place i - meanPlace ψ) ^ 2 * ‖ψ i‖ ^ 2 +
        2 * (meanPlace ψ - c) * (place i * ‖ψ i‖ ^ 2) - 2 * (meanPlace ψ - c) * meanPlace ψ * ‖ψ i‖ ^ 2 +
        (meanPlace ψ - c) ^ 2 * ‖ψ i‖ ^ 2 := fun i => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hm, h1]
    ring
  rw [h]
  nlinarith [sq_nonneg (meanPlace ψ - c)]

noncomputable def heldEnergy (ħ m ω ℓ c : ℝ) (ψ : Fin (n + 1) → ℂ) : ℝ :=
  ħ ^ 2 / (2 * m * ℓ ^ 2) * hopCost ψ + m * ω ^ 2 * ℓ ^ 2 / 2 * spreadAbout ψ c

theorem held_energy_ge_on_cells {ħ m ω ℓ : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hℓ : 0 < ℓ) (c : ℝ)
    {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) (hl : ψ (Fin.last n) = 0) :
    ‖shiftRead ψ‖ * (ħ * ω / 2) ≤ heldEnergy ħ m ω ℓ c ψ := by
  set t := ‖shiftRead ψ‖
  set X := placeSpread ψ
  have ht0 : 0 ≤ t := norm_nonneg _
  have ht1 : t < 1 := shiftRead_lt_one hψ
  have hX : 0 ≤ X := placeSpread_nonneg ψ
  have hlaw : t ^ 2 ≤ 4 * X * (1 - t ^ 2) := spread_law hψ
  have hre : (shiftRead ψ).re ≤ t := Complex.re_le_norm _
  set a := ħ ^ 2 / (m * ℓ ^ 2)
  set b := m * ω ^ 2 * ℓ ^ 2 / 2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hab : a * b = 2 * (ħ * ω / 2) ^ 2 := by
    simp only [a, b]; field_simp

  have hE : a * (1 - t) + b * X ≤ heldEnergy ħ m ω ℓ c ψ := by
    unfold heldEnergy
    rw [hopCost_eq hψ hl]
    have h1 : ħ ^ 2 / (2 * m * ℓ ^ 2) * (2 * (1 - (shiftRead ψ).re)) = a * (1 - (shiftRead ψ).re) := by
      simp only [a]; field_simp
    rw [h1]
    have h2 := spreadAbout_ge hψ c
    have h3 : b * X ≤ m * ω ^ 2 * ℓ ^ 2 / 2 * spreadAbout ψ c := mul_le_mul_of_nonneg_left h2 hb.le
    have h4 : a * (1 - t) ≤ a * (1 - (shiftRead ψ).re) := mul_le_mul_of_nonneg_left (by linarith) ha.le
    linarith

  have h8 : t ^ 2 ≤ 8 * X * (1 - t) := by nlinarith
  set s := ħ * ω / 2
  have hs : 0 < s := by positivity
  have hsq : (s * t) ^ 2 ≤ (a * (1 - t) + b * X) ^ 2 := by
    have : 4 * (a * (1 - t)) * (b * X) ≤ (a * (1 - t) + b * X) ^ 2 := by
      nlinarith [sq_nonneg (a * (1 - t) - b * X)]
    have h4 : (s * t) ^ 2 ≤ 4 * (a * (1 - t)) * (b * X) := by
      have : (s * t) ^ 2 = a * b * t ^ 2 / 2 := by rw [hab]; ring
      rw [this]
      have hab0 : 0 ≤ a * b := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h8 hab0]
    linarith
  have hnn : 0 ≤ a * (1 - t) + b * X := by
    have : 0 ≤ a * (1 - t) := mul_nonneg ha.le (by linarith)
    positivity
  have hst : s * t ≤ a * (1 - t) + b * X := by
    by_contra hcon
    push_neg at hcon
    have := mul_self_lt_mul_self hnn hcon
    nlinarith
  linarith [mul_comm s t]

theorem held_energy_ge {ħ m ω σx σp : ℝ} (hm : 0 < m) (hω : 0 < ω) (hlaw : ħ / 2 ≤ σx * σp) :
    ħ * ω / 2 ≤ σp ^ 2 / (2 * m) + m * ω ^ 2 * σx ^ 2 / 2 := by
  have key : σp ^ 2 / (2 * m) + m * ω ^ 2 * σx ^ 2 / 2 - ω * (σx * σp) = (σp - m * ω * σx) ^ 2 / (2 * m) := by
    field_simp; ring
  have h0 : 0 ≤ (σp - m * ω * σx) ^ 2 / (2 * m) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlaw hω.le]

theorem held_least_spread {ħ m ω σx σp : ℝ} (hm : 0 < m) (hω : 0 < ω) (hx : 0 ≤ σx) (hp : 0 ≤ σp)
    (hlaw : ħ / 2 ≤ σx * σp) (hE : σp ^ 2 / (2 * m) + m * ω ^ 2 * σx ^ 2 / 2 = ħ * ω / 2) :
    σx ^ 2 = ħ / (2 * m * ω) ∧ σp ^ 2 = m * ω * ħ / 2 := by
  have key : σp ^ 2 / (2 * m) + m * ω ^ 2 * σx ^ 2 / 2 - ω * (σx * σp) = (σp - m * ω * σx) ^ 2 / (2 * m) := by
    field_simp; ring
  have h0 : 0 ≤ (σp - m * ω * σx) ^ 2 / (2 * m) := by positivity
  have hprod : ω * (ħ / 2) ≤ ω * (σx * σp) := mul_le_mul_of_nonneg_left hlaw hω.le
  have hsq0 : (σp - m * ω * σx) ^ 2 / (2 * m) = 0 := by nlinarith
  have hpx : σp = m * ω * σx := by
    have : (σp - m * ω * σx) ^ 2 = 0 := by
      rcases div_eq_zero_iff.1 hsq0 with h | h
      · exact h
      · exfalso; linarith
    nlinarith [sq_nonneg (σp - m * ω * σx)]
  have hxp : σx * σp = ħ / 2 := by
    have : ω * (σx * σp) = ω * (ħ / 2) := by nlinarith
    exact mul_left_cancel₀ hω.ne' this
  constructor
  · rw [hpx] at hxp
    field_simp
    nlinarith
  · rw [hpx] at hxp ⊢
    nlinarith

end RecognitionPhysics.Derivation.Foundation.PostingSpread
