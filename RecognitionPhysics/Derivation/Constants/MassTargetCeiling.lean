import RecognitionPhysics.Derivation.Constants.MassFrontierBounds

namespace RecognitionPhysics.Derivation.Constants.MassTargetCeiling

noncomputable section

open MassShape MassTriplet PhiLadder

/-- The proton factor one rung below the balancing pair. -/
def lowerFactor := protonFactor * phi ^ (-1 : ℤ)

/-- At this mass tolerance the lower proton rung first works at the electron upper limit. -/
def switch := (1 - lowerFactor) / (1 + lowerFactor)

theorem factor_bounds : 0.742 < lowerFactor ∧ lowerFactor < 0.744 := by
  have hl : 0.618 < phi⁻¹ := by linarith [phi_inv_bracket_tight.1]
  have hu : phi⁻¹ < 0.6181 := by linarith [phi_inv_bracket_tight.2]
  rw [lowerFactor, zpow_neg_one]
  constructor
  · linarith [mul_le_mul proton_bounds.1.le hl.le (by norm_num) (by linarith [order.2.2])]
  · linarith [mul_le_mul proton_bounds.2.le hu.le (inv_pos.mpr phi_pos).le (by norm_num)]

theorem switch_bounds : 0.146 < switch ∧ switch < 0.149 := by
  have h : 0 < 1 + lowerFactor := by linarith [factor_bounds.1]
  rw [switch, lt_div_iff₀ h, div_lt_iff₀ h]
  constructor <;> linarith [factor_bounds.1, factor_bounds.2]

theorem switch_iff (t : ℝ) : switch ≤ t ↔ 1 - t ≤ (1 + t) * lowerFactor := by
  have h : 0 < 1 + lowerFactor := by linarith [factor_bounds.1]
  rw [switch, div_le_iff₀ h]
  constructor <;> intro ht <;> linarith

/-- Largest electron ratio consistent with all three mass bands when t is feasible. -/
def cap (t : ℝ) := if t < switch then (1 + t) / protonFactor else 1 + t

theorem upper {z t : ℝ} {i j : ℤ} (h : Fit z i j t) : z ≤ cap t := by
  obtain ⟨he, hp, _⟩ := h
  have hu := (band_iff.mp he).2
  obtain ⟨hl, hh⟩ := band_iff.mp hp
  have ha : 0 < protonFactor := by linarith [order.2.2]
  unfold cap
  split_ifs with ht
  · rw [le_div_iff₀ ha]
    by_cases hz : 0 < z
    · rcases lt_or_ge i 0 with hi | hi
      · have hw := zpow_le_zpow_right₀ one_lt_phi.le (show i ≤ -1 by omega)
        have hc : 1 - t ≤ (1 + t) * lowerFactor := by
          rw [lowerFactor, ← mul_assoc]
          exact hl.trans (mul_le_mul (mul_le_mul_of_nonneg_right hu ha.le) hw
            (zpow_pos phi_pos _).le (mul_pos (hz.trans_le hu) ha).le)
        exact (ht.not_ge ((switch_iff t).mpr hc)).elim
      · have hw := zpow_le_zpow_right₀ one_lt_phi.le hi
        rw [zpow_zero] at hw
        linarith [mul_le_mul_of_nonneg_left hw (mul_pos hz ha).le]
    · have ht0 := (abs_nonneg _).trans he
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hz) ha.le]
  · exact hu

theorem attains {t : ℝ} (ht : floorError ≤ t) :
    0 < cap t ∧ ∃ i j, Fit (cap t) i j t := by
  have ha : 0 < protonFactor := by linarith [order.2.2]
  have hpos : 0 < 1 + t := by linarith [numeric.2.1]
  unfold cap
  split_ifs with hs
  · have hp := div_pos hpos ha
    have hq := div_mul_cancel₀ (1 + t) ha.ne.symm
    have hb : balance ≤ (1 + t) / protonFactor :=
      (le_div_iff₀ ha).mpr (by linarith [balanced.1])
    have hl := mul_le_mul_of_nonneg_right hb order.1.le
    have hu := mul_le_mul_of_nonneg_left order.2.1.le hp.le
    have he := mul_le_mul_of_nonneg_left order.2.2.le hp.le
    refine ⟨hp, 0, 0, ?_⟩
    simp only [Fit, zpow_zero, mul_one, band_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [balanced.2]
  · have hlo := (switch_iff t).mp (le_of_not_gt hs)
    have hi := mul_le_mul_of_nonneg_left (show lowerFactor ≤ muonFactor by
      linarith [factor_bounds.2, muon_bounds.1]) hpos.le
    have hl := mul_le_mul_of_nonneg_left order.2.1.le hpos.le
    refine ⟨hpos, -1, 0, ?_⟩
    rw [Fit, mul_assoc _ protonFactor, ← lowerFactor, zpow_zero, mul_one,
      band_iff, band_iff, band_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end

end RecognitionPhysics.Derivation.Constants.MassTargetCeiling
