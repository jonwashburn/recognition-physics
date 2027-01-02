import RecognitionPhysics.Derivation.Constants.FourLoopRows

namespace RecognitionPhysics.Derivation.Constants.FourLoopEnvelope

noncomputable section

open RecognitionPhysics.Constants.FineStructureFourLoopAudit
open FourLoopRows

/-- Ratio between the stiffness coefficients of the weak and one rows. -/
def ratio : ℝ := wRec / (1 - wRec)

theorem weak_law (K lam : ℝ) :
    lawWeak K lam = ratio * lawOne K + lam * conv 2 := by
  unfold lawWeak ratio lawOne wRec
  ring

theorem one_onto (z : ℝ) : lawOne (z / (8 * (1 - wRec))) = z := by
  unfold lawOne wRec
  ring

theorem at_fixed_strength (lam n : ℝ) :
    (∃ K, Fits K lam n) ↔ ∃ z, Bands (ratio * z + lam * conv 2) z n := by
  constructor
  · rintro ⟨K, h⟩
    rw [fits_iff, weak_law] at h
    exact ⟨_, h⟩
  · rintro ⟨z, h⟩
    refine ⟨z / (8 * (1 - wRec)), ?_⟩
    rw [fits_iff, weak_law, one_onto]
    exact h

theorem intervals {a b c d r f : ℝ} (hr : 0 < r) :
    (∃ z, a ≤ r * z + f ∧ r * z + f ≤ b ∧ c ≤ z ∧ z ≤ d) ↔
      a ≤ b ∧ c ≤ d ∧ a - r * d ≤ f ∧ f ≤ b - r * c := by
  constructor
  · rintro ⟨z, h1, h2, h3, h4⟩
    exact ⟨h1.trans h2, h3.trans h4, by linarith [mul_le_mul_of_nonneg_left h4 hr.le],
      by linarith [mul_le_mul_of_nonneg_left h3 hr.le]⟩
  · rintro ⟨hab, hcd, h1, h2⟩
    let z := max c ((a - f) / r)
    have hx : (a - f) / r ≤ z := le_max_right _ _
    have hy : z ≤ (b - f) / r := max_le ((le_div_iff₀ hr).mpr (by linarith))
      ((div_le_div_iff_of_pos_right hr).mpr (by linarith))
    rw [div_le_iff₀ hr] at hx
    rw [le_div_iff₀ hr] at hy
    exact ⟨z, by linarith, by linarith, le_max_left _ _,
      max_le hcd ((div_le_iff₀ hr).mpr (by linarith))⟩

def floorWidth : ℝ := (highW - lowW) / (2 * sigW)
def spread : ℝ := sigW + ratio * sigO
def left (n : ℝ) : ℝ := (highW - ratio * lowO - n * spread) / conv 2
def right (n : ℝ) : ℝ := (lowW - ratio * highO + n * spread) / conv 2

theorem conv_pos : 0 < conv 2 := lt_trans (by norm_num) conv_windows.1

theorem spread_pos : 0 < spread := by norm_num [spread, ratio, wRec, sigW, sigO]

theorem fits_some_iff (lam n : ℝ) :
    (∃ K, Fits K lam n) ↔ floorWidth ≤ n ∧ left n ≤ lam ∧ lam ≤ right n := by
  have hr : 0 < ratio := by norm_num [ratio, wRec]
  rw [at_fixed_strength]
  simp only [Bands]
  rw [intervals hr, left, right, div_le_iff₀ conv_pos, le_div_iff₀ conv_pos]
  unfold floorWidth spread highW lowW highO lowO ratio wRec sigW sigO xDGG14_w xDGG14_o
    xMR19_w xMR19_o sh4w sh4o
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Least achievable maximum absolute pull, as a function of the conversion strength. -/
def width (lam : ℝ) : ℝ :=
  max floorWidth (max ((highW - ratio * lowO - lam * conv 2) / spread)
    ((lam * conv 2 - lowW + ratio * highO) / spread))

theorem width_iff (lam n : ℝ) :
    (∃ K, Fits K lam n) ↔ width lam ≤ n := by
  rw [fits_some_iff, width, max_le_iff, max_le_iff, left, right,
    div_le_iff₀ conv_pos, le_div_iff₀ conv_pos, div_le_iff₀ spread_pos, div_le_iff₀ spread_pos]
  constructor <;> rintro ⟨h, a, b⟩ <;> exact ⟨h, by linarith, by linarith⟩

theorem sharp_width (lam : ℝ) :
    IsLeast {n | ∃ K, Fits K lam n} (width lam) :=
  ⟨(width_iff _ _).mpr le_rfl, fun _ h => (width_iff _ _).mp h⟩

end

end RecognitionPhysics.Derivation.Constants.FourLoopEnvelope
