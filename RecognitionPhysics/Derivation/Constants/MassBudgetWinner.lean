import RecognitionPhysics.Derivation.Constants.MassBudgetProton

namespace RecognitionPhysics.Derivation.Constants.MassBudgetWinner

noncomputable section

open MassShape MassTriplet MassCalibrationRatios MassCalibrationIdentity MassAnchorCost MassBudget
open MassBudgetProton NativeScaleCompatibility RSNativeUnits

theorem edge_attained {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold)
    {a : ExternalCalibration} (ha : actionRatio a = 1 - d ∧ gravityRatio a = 1 + d)
    {t : ℝ} (ht : edgeError d ≤ t) :
    Budget a d ∧ CalibratedFit a (-106) (-90) (-95) t := by
  have he := realized (edge_pos hd hu) (by linarith : 0 < 1 + d) (equation_edge hd hu) ha
  have hs := edge_pos hd hu
  have hlo := mul_le_mul_of_nonneg_right (edge_bounds hd hu).1 order.1.le
  have hmu := mul_le_mul_of_nonneg_left order.2.1.le hs.le
  have hel := mul_le_mul_of_nonneg_left order.2.2.le hs.le
  have hf := (error_bounds hd hu).1
  constructor
  · rw [Budget, ha.1, ha.2, band_iff, band_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [coordinates, he]
  norm_num only [show (-106 : ℤ) + 106 = 0 by norm_num, show (-90 : ℤ) + 90 = 0 by norm_num,
    show (-95 : ℤ) + 95 = 0 by norm_num, zpow_zero, mul_one, band_iff]
  unfold edgeError at ht hf
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [balanced.2]

theorem edge_unique {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold)
    {a : ExternalCalibration} {e p m : ℤ} {t : ℝ} (ha : Budget a d)
    (hf : CalibratedFit a e p m t) (ht : t ≤ edgeError d) :
    t = edgeError d ∧ actionRatio a = 1 - d ∧ gravityRatio a = 1 + d ∧
      e = -106 ∧ p = -90 ∧ m = -95 := by
  obtain ⟨he, hp, hm⟩ := (coordinates _ _ _ _ _).mp hf
  obtain ⟨hw, hs, hk⟩ := edge_forced hd hu ha hp ht
  have hx := identity a
  rw [hs] at hx he hm
  have haz := (band_iff.mp ha.1).1
  have hgz := (band_iff.mp ha.2).2
  have hsq := sq_pos_of_pos (edge_pos hd hu)
  have hal : actionRatio a = 1 - d :=
    le_antisymm ((mul_le_mul_iff_of_pos_left ratio_pos).mp
      (by linarith [equation_edge hd hu, mul_le_mul_of_nonneg_left hgz hsq.le])) haz
  have hgl : gravityRatio a = 1 + d := by
    rw [hal, ← equation_edge hd hu] at hx
    exact mul_left_cancel₀ hsq.ne.symm hx
  obtain ⟨hl, hh⟩ := edge_bounds hd hu
  have hr := (error_bounds hd hu).2
  have heq := zero_shift (edge_pos hd hu) (by linarith) (by linarith [numeric.1.1]) he
  have hmu := mul_le_mul_of_nonneg_left order.2.1.le (edge_pos hd hu).le
  have hml := mul_le_mul_of_nonneg_right hl order.1.le
  have hmq := zero_shift (mul_pos (edge_pos hd hu) order.1) (by linarith)
    (by linarith [balanced.2, numeric.2.2]) hm
  exact ⟨hw, hal, hgl, by omega, by omega, by omega⟩

theorem minimizer {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold) :
    ∃! a : ExternalCalibration,
      Budget a d ∧ ∃ e p m, CalibratedFit a e p m (edgeError d) := by
  obtain ⟨a, ha, huq⟩ := unique_pair (show 0 < 1 - d by linarith [threshold_bounds.2])
    (show 0 < 1 + d by linarith)
  obtain ⟨hb, hf⟩ := edge_attained hd hu ha le_rfl
  refine ⟨a, ⟨hb, -106, -90, -95, hf⟩, ?_⟩
  rintro b ⟨hc, _, _, _, hm⟩
  obtain ⟨_, hh, hg, _⟩ := edge_unique hd hu hc hm le_rfl
  exact huq b ⟨hh, hg⟩

end

end RecognitionPhysics.Derivation.Constants.MassBudgetWinner
