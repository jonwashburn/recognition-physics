import RecognitionPhysics.Derivation.Constants.FourLoopEnvelope

namespace RecognitionPhysics.Derivation.Constants.FourLoopStrength

noncomputable section

open RecognitionPhysics.Constants.FineStructureFourLoopAudit
open FourLoopRows FourLoopEnvelope

theorem floor_value : floorWidth = 2213 / 2215 := by
  norm_num [floorWidth, highW, lowW, xDGG14_w, xMR19_w, sh4w, sigW]

theorem strengths_at_floor :
    1.08413 < left floorWidth ∧ left floorWidth < 1.08414 ∧
    1.17238 < right floorWidth ∧ right floorWidth < 1.17240 := by
  obtain ⟨h1, h2, _⟩ := conv_windows
  rw [floor_value, left, right, lt_div_iff₀ conv_pos, div_lt_iff₀ conv_pos,
    lt_div_iff₀ conv_pos, div_lt_iff₀ conv_pos]
  unfold highW lowO lowW highO spread ratio wRec xDGG14_w xDGG14_o xMR19_w xMR19_o
    sh4w sh4o sigW sigO
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem shared_minimum :
    IsLeast {n | ∃ K lam, Fits K lam n} floorWidth := by
  obtain ⟨_, h1, h2, _⟩ := strengths_at_floor
  obtain ⟨K, hk⟩ := (fits_some_iff 1.1 floorWidth).mpr ⟨le_rfl, by linarith, by linarith⟩
  refine ⟨⟨K, 1.1, hk⟩, ?_⟩
  rintro n ⟨k, lam, h⟩
  exact ((fits_some_iff lam n).mp ⟨k, h⟩).1

theorem optimal_strengths (lam : ℝ) :
    width lam = floorWidth ↔ left floorWidth ≤ lam ∧ lam ≤ right floorWidth := by
  constructor
  · intro h
    exact ((fits_some_iff lam floorWidth).mp ((width_iff _ _).mpr h.le)).2
  · intro h
    exact le_antisymm ((width_iff _ _).mp ((fits_some_iff _ _).mpr ⟨le_rfl, h⟩))
      (le_max_left _ _)

theorem optimal_weak_target {K lam : ℝ} (h : Fits K lam floorWidth) :
    lawWeak K lam = (lowW + highW) / 2 := by
  obtain ⟨h1, h2, _⟩ := (fits_iff _ _ _).mp h
  rw [floor_value] at h1 h2
  unfold highW lowW xDGG14_w xMR19_w sh4w sigW at *
  linarith

theorem one_width_strengths :
    1.08391 < left 1 ∧ left 1 < 1.08392 ∧
    1.17260 < right 1 ∧ right 1 < 1.17261 := by
  obtain ⟨h1, h2, _⟩ := conv_windows
  rw [left, right, lt_div_iff₀ conv_pos, div_lt_iff₀ conv_pos,
    lt_div_iff₀ conv_pos, div_lt_iff₀ conv_pos]
  unfold highW lowO lowW highO spread ratio wRec xDGG14_w xDGG14_o xMR19_w xMR19_o
    sh4w sh4o sigW sigO
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem unit_strength_width :
    width 1 = (highW - ratio * lowO - conv 2) / spread ∧
      1.34981 < width 1 ∧ width 1 < 1.34983 := by
  obtain ⟨h1, h2, _⟩ := conv_windows
  have h : 1.34981 < (highW - ratio * lowO - conv 2) / spread ∧
      (highW - ratio * lowO - conv 2) / spread < 1.34983 ∧
      (conv 2 - lowW + ratio * highO) / spread < 1.34981 := by
    rw [lt_div_iff₀ spread_pos, div_lt_iff₀ spread_pos, div_lt_iff₀ spread_pos]
    unfold highW lowO lowW highO spread ratio wRec xDGG14_w xDGG14_o xMR19_w xMR19_o
      sh4w sh4o sigW sigO
    exact ⟨by linarith, by linarith, by linarith⟩
  have e : width 1 = (highW - ratio * lowO - conv 2) / spread := by
    rw [width, one_mul, max_eq_left (h.2.2.le.trans h.1.le),
      max_eq_right ((show floorWidth ≤ 1.34981 by rw [floor_value]; norm_num).trans h.1.le)]
  exact ⟨e, e.symm ▸ h.1, e.symm ▸ h.2.1⟩

theorem integer_constraint {m : ℤ} (h : width m ≤ 1.35) : m = 1 := by
  obtain ⟨_, hm, hn⟩ := (fits_some_iff m 1.35).mp ((width_iff _ _).mpr h)
  obtain ⟨h1, h2, _⟩ := conv_windows
  have hb : 0 < left 1.35 ∧ right 1.35 < 2 := by
    rw [left, right, lt_div_iff₀ conv_pos, div_lt_iff₀ conv_pos]
    unfold highW lowO lowW highO spread ratio wRec xDGG14_w xDGG14_o xMR19_w xMR19_o
      sh4w sh4o sigW sigO
    exact ⟨by linarith, by linarith⟩
  have hpos : (0 : ℤ) < m := by exact_mod_cast hb.1.trans_le hm
  have hlt : m < (2 : ℤ) := by exact_mod_cast hn.trans_lt hb.2
  omega

theorem integer_minimum :
    IsLeast {n | ∃ K, ∃ m : ℤ, Fits K m n} (width 1) := by
  obtain ⟨k, hk⟩ := (sharp_width 1).1
  refine ⟨⟨k, 1, by simpa using hk⟩, ?_⟩
  rintro n ⟨K, m, hm⟩
  have hs := (width_iff m n).mp ⟨K, hm⟩
  by_contra! h
  have he := integer_constraint (hs.trans (by linarith [unit_strength_width.2.2]))
  subst m
  simp only [Int.cast_one] at hs
  exact h.not_ge hs

end

end RecognitionPhysics.Derivation.Constants.FourLoopStrength
