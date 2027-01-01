import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.PascalRow
import RecognitionPhysics.Derivation.Foundation.PostingSpread.HeldFloor

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open Finset

noncomputable def paddedPascal (M : ℕ) : Fin (M + 3) → ℂ := fun i => (pascalProfile M i : ℂ)

theorem pascalProfile_beyond (M : ℕ) : pascalProfile M (M + 2) = 0 := by
  unfold pascalProfile
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

theorem norm_profile_sq (M i : ℕ) : ‖(pascalProfile M i : ℂ)‖ ^ 2 = ((M + 1).choose i : ℝ) ^ 2 / rowNorm M := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, pascalProfile_sq]

theorem sum_padded (M : ℕ) (g : ℕ → ℝ) :
    ∑ i : Fin (M + 3), g i * ((M + 1).choose (i : ℕ) : ℝ) ^ 2 = ∑ i ∈ range (M + 2), g i * ((M + 1).choose i : ℝ) ^ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => g i * ((M + 1).choose i : ℝ) ^ 2) (M + 3), Finset.sum_range_succ,
    Nat.choose_eq_zero_of_lt (by omega : M + 1 < M + 2)]
  simp

theorem padded_last (M : ℕ) : paddedPascal M (Fin.last (M + 2)) = 0 := by
  unfold paddedPascal
  rw [Fin.val_last, pascalProfile_beyond]
  simp

theorem padded_count (M : ℕ) : count (paddedPascal M) = 1 := by
  unfold count paddedPascal
  simp only [norm_profile_sq]
  have h := sum_padded M (fun _ => 1 / rowNorm M)
  simp only [one_div, ← div_eq_inv_mul] at h
  have h' : ∀ i : Fin (M + 3), ((M + 1).choose (i : ℕ) : ℝ) ^ 2 / rowNorm M =
      (rowNorm M)⁻¹ * ((M + 1).choose (i : ℕ) : ℝ) ^ 2 := fun i => by ring
  simp only [h', ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun i => ((M + 1).choose i : ℝ) ^ 2) (M + 3), Finset.sum_range_succ,
    Nat.choose_eq_zero_of_lt (by omega : M + 1 < M + 2)]
  have hs : (∑ i ∈ range (M + 2), ((M + 1).choose i : ℝ) ^ 2) = rowNorm M := by
    unfold rowNorm; exact_mod_cast row_sq_sum (M + 1)
  rw [hs]
  simp [(rowNorm_pos M).ne']

theorem padded_spreadAbout (M : ℕ) :
    spreadAbout (paddedPascal M) (((M : ℝ) + 1) / 2) = ((M : ℝ) + 1) ^ 2 / (4 * (2 * (M : ℝ) + 1)) := by
  unfold spreadAbout paddedPascal place
  simp only [norm_profile_sq]
  have hpt : ∀ i : Fin (M + 3), (((i : ℕ) : ℝ) - ((M : ℝ) + 1) / 2) ^ 2 * (((M + 1).choose (i : ℕ) : ℝ) ^ 2 / rowNorm M) =
      ((((i : ℕ) : ℝ) - ((M : ℝ) + 1) / 2) ^ 2 / rowNorm M) * ((M + 1).choose (i : ℕ) : ℝ) ^ 2 := fun i => by ring
  simp only [hpt]
  rw [sum_padded M (fun i => (((i : ℝ) - ((M : ℝ) + 1) / 2) ^ 2 / rowNorm M))]

  have e : ∀ i ∈ range (M + 2), (((i : ℝ) - ((M : ℝ) + 1) / 2) ^ 2 / rowNorm M) * ((M + 1).choose i : ℝ) ^ 2 =
      ((i : ℝ) ^ 2 * ((M + 1).choose i : ℝ) ^ 2 - ((M : ℝ) + 1) * ((i : ℝ) * ((M + 1).choose i : ℝ) ^ 2) +
        ((M : ℝ) + 1) ^ 2 / 4 * ((M + 1).choose i : ℝ) ^ 2) / rowNorm M := fun i _ => by ring
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h0 : (∑ i ∈ range (M + 2), ((M + 1).choose i : ℝ) ^ 2) = rowNorm M := by
    unfold rowNorm; exact_mod_cast row_sq_sum (M + 1)
  have h1 : 2 * (∑ i ∈ range (M + 2), (i : ℝ) * ((M + 1).choose i : ℝ) ^ 2) = ((M : ℝ) + 1) * rowNorm M := by
    have h := row_moment1 (M + 1)
    rw [row_sq_sum] at h
    unfold rowNorm; exact_mod_cast h
  have h2 : (∑ i ∈ range (M + 2), (i : ℝ) ^ 2 * ((M + 1).choose i : ℝ) ^ 2) =
      ((M : ℝ) + 1) ^ 2 * ((2 * M).choose M : ℝ) := by exact_mod_cast row_moment2 M
  have hc : ((M : ℝ) + 1) * rowNorm M = 2 * (2 * (M : ℝ) + 1) * ((2 * M).choose M : ℝ) := by
    unfold rowNorm; exact_mod_cast central_step M
  have hc' : ((2 * M).choose M : ℝ) = ((M : ℝ) + 1) * rowNorm M / (2 * (2 * (M : ℝ) + 1)) := by
    rw [eq_div_iff (by positivity)]; linarith
  have h1' : (∑ i ∈ range (M + 2), (i : ℝ) * ((M + 1).choose i : ℝ) ^ 2) = ((M : ℝ) + 1) * rowNorm M / 2 := by
    linarith
  rw [h0, h1', h2, hc']
  have hn := (rowNorm_pos M).ne'
  field_simp
  ring

theorem padded_shiftRead (M : ℕ) :
    shiftRead (paddedPascal M) = ((((M : ℝ) + 1) / ((M : ℝ) + 2) : ℝ) : ℂ) := by
  unfold shiftRead ip
  rw [Fin.sum_univ_succ, shift_zero, mul_zero, zero_add]
  simp only [shift_succ, paddedPascal, Complex.conj_ofReal]
  have hsum : (∑ j : Fin (M + 2), (pascalProfile M (j.succ : ℕ) : ℂ) * (pascalProfile M (j.castSucc : ℕ) : ℂ)) =
      ((∑ j ∈ range (M + 1), pascalProfile M (j + 1) * pascalProfile M j : ℝ) : ℂ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => pascalProfile M (j + 1) * pascalProfile M j) (M + 1)]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last, pascalProfile_beyond]
    push_cast
    simp
  rw [hsum]
  congr 1
  have hpt : ∀ j, pascalProfile M (j + 1) * pascalProfile M j =
      ((M + 1).choose j : ℝ) * ((M + 1).choose (j + 1) : ℝ) / rowNorm M := by
    intro j
    unfold pascalProfile
    rw [div_mul_div_comm, Real.mul_self_sqrt (rowNorm_pos M).le]
    ring
  simp only [hpt]
  rw [← Finset.sum_div]
  have hT : (∑ j ∈ range (M + 1), ((M + 1).choose j : ℝ) * ((M + 1).choose (j + 1) : ℝ)) =
      ((2 * (M + 1)).choose M : ℝ) := by exact_mod_cast row_pair_sum M
  have hP : ((2 * (M + 1)).choose M : ℝ) * ((M : ℝ) + 2) = rowNorm M * ((M : ℝ) + 1) := by
    unfold rowNorm; exact_mod_cast pair_step M
  rw [hT]
  have hn := (rowNorm_pos M).ne'
  have h2 : ((M : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  linarith

theorem padded_heldEnergy (ħ m ω ℓ : ℝ) (hm : 0 < m) (hℓ : 0 < ℓ) (M : ℕ) :
    heldEnergy ħ m ω ℓ (((M : ℝ) + 1) / 2) (paddedPascal M) =
      ħ ^ 2 / (m * ℓ ^ 2) / ((M : ℝ) + 2) + m * ω ^ 2 * ℓ ^ 2 / 2 * (((M : ℝ) + 1) ^ 2 / (4 * (2 * (M : ℝ) + 1))) := by
  unfold heldEnergy
  rw [hopCost_eq (padded_count M) (padded_last M), padded_shiftRead, Complex.ofReal_re, padded_spreadAbout]
  have h2 : ((M : ℝ) + 2) ≠ 0 := by positivity
  field_simp
  ring

theorem held_ceiling {ħ m ω ℓ : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hℓ : 0 < ℓ) :
    ∃ M : ℕ, count (paddedPascal M) = 1 ∧ paddedPascal M (Fin.last (M + 2)) = 0 ∧
      heldEnergy ħ m ω ℓ (((M : ℝ) + 1) / 2) (paddedPascal M) ≤ ħ * ω / 2 + m * ω ^ 2 * ℓ ^ 2 / 8 := by
  set a := ħ ^ 2 / (m * ℓ ^ 2) with ha_def
  set b := m * ω ^ 2 * ℓ ^ 2 / 2 with hb_def
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set x := Real.sqrt (8 * a / b)
  have hx : 0 < x := Real.sqrt_pos.2 (by positivity)
  have hx2 : x ^ 2 = 8 * a / b := Real.sq_sqrt (by positivity)
  have hceil : 0 < ⌈x⌉₊ := Nat.ceil_pos.2 hx
  refine ⟨⌈x⌉₊ - 1, padded_count _, padded_last _, ?_⟩
  rw [padded_heldEnergy ħ m ω ℓ hm hℓ]
  set M := ⌈x⌉₊ - 1
  have hMN : (M : ℝ) + 1 = (⌈x⌉₊ : ℝ) := by
    have : M + 1 = ⌈x⌉₊ := by omega
    exact_mod_cast this
  have hcx : x ≤ (M : ℝ) + 1 := by rw [hMN]; exact Nat.le_ceil x
  have hcx' : (M : ℝ) + 1 < x + 1 := by rw [hMN]; exact Nat.ceil_lt_add_one hx.le
  set K := (M : ℝ) + 2
  have hK : x < K := by simp only [K]; linarith
  have hK' : K < x + 2 := by simp only [K]; linarith
  have hKpos : 0 < K := by linarith

  have hspring : ((M : ℝ) + 1) ^ 2 / (4 * (2 * (M : ℝ) + 1)) ≤ K / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    simp only [K]
    nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]
  have h1 : a / K ≤ a / x := div_le_div_of_nonneg_left ha.le hx hK.le
  have h2 : b * (((M : ℝ) + 1) ^ 2 / (4 * (2 * (M : ℝ) + 1))) ≤ b * (x + 2) / 8 := by
    have := mul_le_mul_of_nonneg_left hspring hb.le
    have h3 : b * (K / 8) ≤ b * (x + 2) / 8 := by
      have := mul_le_mul_of_nonneg_left hK'.le hb.le
      linarith
    linarith

  have hax : a / x = b * x / 8 := by
    rw [div_eq_iff hx.ne']
    have : b * x / 8 * x = b * x ^ 2 / 8 := by ring
    rw [this, hx2]
    field_simp
  have hs : b * x / 4 = ħ * ω / 2 := by
    have hsq : (b * x / 4) ^ 2 = (ħ * ω / 2) ^ 2 := by
      have : (b * x / 4) ^ 2 = b ^ 2 * x ^ 2 / 16 := by ring
      rw [this, hx2]
      simp only [a, b]
      field_simp
      ring
    have h0 : 0 ≤ b * x / 4 := by positivity
    have h0' : 0 ≤ ħ * ω / 2 := by positivity
    nlinarith [sq_nonneg (b * x / 4 - ħ * ω / 2), sq_nonneg (b * x / 4 + ħ * ω / 2)]
  have hb8 : b * 2 / 8 = m * ω ^ 2 * ℓ ^ 2 / 8 := by simp only [b]; ring
  calc a / K + b * (((M : ℝ) + 1) ^ 2 / (4 * (2 * (M : ℝ) + 1)))
      ≤ a / x + b * (x + 2) / 8 := by linarith
    _ = b * x / 4 + b * 2 / 8 := by rw [hax]; ring
    _ = ħ * ω / 2 + m * ω ^ 2 * ℓ ^ 2 / 8 := by rw [hs, hb8]

theorem least_held_energy_two_sided {ħ m ω ℓ : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (hω : 0 < ω) (hℓ : 0 < ℓ) :
    (∀ (n : ℕ) (c : ℝ) (ψ : Fin (n + 1) → ℂ), count ψ = 1 → ψ (Fin.last n) = 0 →
      ħ * ω / 2 * (2 * ħ / (2 * ħ + m * ω * ℓ ^ 2)) ≤ heldEnergy ħ m ω ℓ c ψ) ∧
    (∃ (n : ℕ) (c : ℝ) (ψ : Fin (n + 1) → ℂ), count ψ = 1 ∧ ψ (Fin.last n) = 0 ∧
      heldEnergy ħ m ω ℓ c ψ ≤ ħ * ω / 2 + m * ω ^ 2 * ℓ ^ 2 / 8) := by
  refine ⟨fun n c ψ hψ hl => held_floor hħ hm hω hℓ c hψ hl, ?_⟩
  obtain ⟨M, h1, h2, h3⟩ := held_ceiling hħ hm hω hℓ
  exact ⟨M + 2, ((M : ℝ) + 1) / 2, paddedPascal M, h1, h2, h3⟩

end RecognitionPhysics.Derivation.Foundation.PostingSpread
