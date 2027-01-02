import RecognitionPhysics.Derivation.Constants.MassShape

namespace RecognitionPhysics.Derivation.Constants.MassTriplet

noncomputable section

open MassShape PhiLadder

/-- Normalized mass errors with integer offsets from gaps 16 and 11. -/
def Fit (z : ℝ) (i j : ℤ) (t : ℝ) : Prop :=
  Band t z ∧ Band t (z * protonFactor * phi ^ i) ∧ Band t (z * muonFactor * phi ^ j)

theorem zero_shift {u t : ℝ} {k : ℤ} (hpos : 0 < u)
    (hl : u * 0.619 < 1 - t) (hu : 1 + t < u * 1.618)
    (h : Band t (u * phi ^ k)) : k = 0 := by
  obtain ⟨ha, hb⟩ := band_iff.mp h
  rcases lt_trichotomy k 0 with hneg | hz | hposk
  · have hx : phi ^ k < 0.619 := by
      apply lt_of_le_of_lt (zpow_le_zpow_right₀ one_lt_phi.le (show k ≤ -1 by omega))
      rw [zpow_neg_one]
      linarith [phi_inv_bracket_tight.2]
    exact (not_lt.mpr ha ((mul_lt_mul_of_pos_left hx hpos).trans hl)).elim
  · exact hz
  · have hx : 1.618 < phi ^ k := by
      apply lt_of_lt_of_le _ (zpow_le_zpow_right₀ one_lt_phi.le (show 1 ≤ k by omega))
      rw [zpow_one]
      linarith [phi_bracket_tight.1]
    exact (not_lt.mpr hb (hu.trans (mul_lt_mul_of_pos_left hx hpos))).elim

theorem shifts {z t : ℝ} {i j : ℤ} (h : Fit z i j t) (ht : t ≤ 0.112) :
    i = 0 ∧ j = 0 := by
  obtain ⟨he, hp, hm⟩ := h
  obtain ⟨hl, hu⟩ := band_iff.mp he
  have force {a : ℝ} {k : ℤ} (ha : 0.962 < a) (hb : a < 1.202)
      (hk : Band t (z * a * phi ^ k)) : k = 0 := by
    have hz : 0.888 ≤ z := by linarith
    have hy : z ≤ 1.112 := by linarith
    have hlo := mul_le_mul hz ha.le (by norm_num) (by linarith)
    have hhi := mul_le_mul hy hb.le (by linarith) (by norm_num)
    exact zero_shift (by linarith) (by linarith) (by linarith) hk
  exact ⟨force (by linarith [proton_bounds.1]) (by linarith [proton_bounds.2]) hp,
    force (by linarith [muon_bounds.1]) (by linarith [muon_bounds.2]) hm⟩

theorem rigidity {z t : ℝ} {i j : ℤ} (h : Fit z i j t) (ht : t ≤ floorError) :
    t = floorError ∧ z = balance ∧ i = 0 ∧ j = 0 := by
  obtain ⟨rfl, rfl⟩ := shifts h (by linarith [numeric.2.2])
  obtain ⟨_, hp, hm⟩ := h
  simp only [zpow_zero, mul_one, band_iff] at hp hm
  have he : z = balance := le_antisymm
    ((mul_le_mul_iff_of_pos_right (show 0 < protonFactor by linarith [order.2.2])).mp
      (by linarith [balanced.1]))
    ((mul_le_mul_iff_of_pos_right order.1).mp (by linarith [balanced.2]))
  subst z
  exact ⟨by linarith [balanced.1], rfl, rfl, rfl⟩

theorem lower {z t : ℝ} {i j : ℤ} (h : Fit z i j t) : floorError ≤ t := by
  by_contra! hlt
  exact hlt.ne (rigidity h hlt.le).1

theorem attain {t : ℝ} (ht : floorError ≤ t) : Fit balance 0 0 t := by
  simp only [Fit, zpow_zero, mul_one, band_iff, balanced.1, balanced.2]
  obtain ⟨⟨hl, hu⟩, hf, _⟩ := numeric
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

end

end RecognitionPhysics.Derivation.Constants.MassTriplet
