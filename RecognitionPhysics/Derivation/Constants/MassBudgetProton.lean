import RecognitionPhysics.Derivation.Constants.MassBudget

namespace RecognitionPhysics.Derivation.Constants.MassBudgetProton

noncomputable section

open MassShape MassCalibrationRatios MassCalibrationIdentity MassBudget NativeScaleCompatibility
open PhiLadder RSNativeUnits

def edgeError (d : ℝ) := edge d * protonFactor - 1

theorem error_bounds {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold) :
    floorError ≤ edgeError d ∧ edgeError d < 0.215 := by
  obtain ⟨hl, hh⟩ := edge_bounds hd hu
  have hp : 0 < protonFactor := by linarith [order.2.2]
  unfold edgeError
  exact ⟨by linarith [balanced.1, mul_le_mul_of_nonneg_right hl hp.le],
    by linarith [mul_le_mul hh.le proton_bounds.2.le hp.le (by norm_num)]⟩

/-- At the largest allowed scale, every lower proton rung still misses by more
    than the excess of the central rung at the smallest allowed scale. -/
theorem lower_rungs {s u : ℝ} {k : ℤ} (hs : 0.923 < s) (ht : s < 1.010)
    (hq : s * u ≤ couplingRatio) (hk : k < 0) :
    s * protonFactor + u * protonFactor * phi ^ k < 2 := by
  have hsp : 0 < s := by linarith
  have hpp : 0 < protonFactor := by linarith [order.2.2]
  have hr : phi ^ k < 0.619 := by
    apply lt_of_le_of_lt (zpow_le_zpow_right₀ one_lt_phi.le (show k ≤ -1 by omega))
    rw [zpow_neg_one]
    linarith [phi_inv_bracket_tight.2]
  have hbound : s * u * phi ^ k ≤ 1.020 * 0.619 :=
    mul_le_mul (by linarith [ratio_bounds.2]) hr.le (zpow_pos phi_pos k).le (by norm_num)
  have hquad : (s ^ 2 + 1.020 * 0.619) * 1.202 < s * 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr ht.le)]
  apply (mul_lt_mul_iff_of_pos_left hsp).mp
  calc
    _ = (s ^ 2 + s * u * phi ^ k) * protonFactor := by ring
    _ ≤ (s ^ 2 + 1.020 * 0.619) * 1.202 :=
      mul_le_mul (add_le_add_right hbound _) (by linarith [proton_bounds.2]) hpp.le
        (by positivity)
    _ < _ := hquad

theorem edge_forced {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold)
    {a : ExternalCalibration} (ha : Budget a d) {k : ℤ} {t : ℝ}
    (hk : Band t (origin a * protonFactor * phi ^ k)) (ht : t ≤ edgeError d) :
    t = edgeError d ∧ origin a = edge d ∧ k = 0 := by
  obtain ⟨hl, hh⟩ := band_iff.mp hk
  obtain ⟨hs, hq⟩ := feasible_bounds hd hu ha
  obtain ⟨hb, hc⟩ := edge_bounds hd hu
  have hp : 0 < protonFactor := by linarith [order.2.2]
  have hx := mul_pos (origin_pos a) hp
  have hle := mul_le_mul_of_nonneg_right hs hp.le
  unfold edgeError at *
  rcases lt_trichotomy k 0 with h | h | h
  · have hw := lower_rungs (by linarith [numeric.1.1]) hc hq h
    linarith
  · subst k
    rw [zpow_zero, mul_one] at hh
    exact ⟨by linarith, le_antisymm ((mul_le_mul_iff_of_pos_right hp).mp (by linarith)) hs, rfl⟩
  · have hw : phi ^ (0 : ℤ) < phi ^ k := zpow_right_strictMono₀ one_lt_phi h
    rw [zpow_zero] at hw
    linarith [mul_lt_mul_of_pos_left hw hx]

end

end RecognitionPhysics.Derivation.Constants.MassBudgetProton
