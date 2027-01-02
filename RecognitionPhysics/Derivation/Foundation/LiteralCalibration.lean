import RecognitionPhysics.Derivation.Foundation.OrderedCost

namespace RecognitionPhysics.Derivation.Foundation.LiteralCalibration

noncomputable section

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost

def reading (κ a b : ℝ) : ℝ := ratioMeter (encodedEnergy a b 1) (unitProgram κ a b)

theorem reading_eq {κ a b : ℝ} (hk : 0 < κ) (ha : 0 < a) (hb : 0 < b) :
    reading κ a b = 2 / κ * Jcost (a / b) := by
  rw [← meter_eq_jcost hk ha hb, reading]
  field_simp

theorem exact_on_counts {κ : ℝ} (hk : 0 < κ) {F : ℝ → ℝ} :
    ReportsNativeLinear F κ ↔ ∀ a b : ℕ, 0 < a → 0 < b →
      F ((a : ℝ) / b) = 2 / κ * Jcost ((a : ℝ) / b) := by
  have h (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :=
    reading_eq hk (show 0 < (a : ℝ) by exact_mod_cast ha) (show 0 < (b : ℝ) by exact_mod_cast hb)
  constructor
  · exact fun hr a b ha hb => (hr a b ha hb).trans (h a b ha hb)
  · exact fun hr a b ha hb => (hr a b ha hb).trans (h a b ha hb).symm

/-- Given literal reports, bracketing alone is equivalent to exact extension. -/
theorem exact_iff_bracketed {κ : ℝ} (hk : 0 < κ) {F : ℝ → ℝ}
    (hr : ReportsNativeLinear F κ) :
    (∀ x, 0 < x → F x = 2 / κ * Jcost x) ↔ Bracketed F := by
  constructor
  · intro h
    apply ordered_bracketed
    exact ordered_of_affine (show 0 ≤ 2 / κ by positivity) (e := 0)
      (fun x hx => by simpa only [affineCost, add_zero] using h x hx)
  · intro h x hx
    have hc := affine_continuous (2 / κ) 0
    have he := extend_band h hc hc (fun a b ha hb => by
      simp [affineCost, (exact_on_counts hk).1 hr a b ha hb]) x hx
    simpa only [affineCost, add_zero] using le_antisymm he.2 he.1

theorem exact_iff_ordered {κ : ℝ} (hk : 0 < κ) {F : ℝ → ℝ}
    (hr : ReportsNativeLinear F κ) :
    (∀ x, 0 < x → F x = 2 / κ * Jcost x) ↔ Ordered F := by
  constructor
  · intro h
    exact ordered_of_affine (show 0 ≤ 2 / κ by positivity) (e := 0)
      (fun x hx => by simpa only [affineCost, add_zero] using h x hx)
  · exact fun h => (exact_iff_bracketed hk hr).2 (ordered_bracketed h)

/-- A single positive calibration is already fixed by the 2 to 1 count report. -/
theorem at_two {κ : ℝ} (hk : 0 < κ) {F : ℝ → ℝ} (hr : ReportsNativeLinear F κ) :
    4 * F 2 = 2 / κ := by
  have he := (exact_on_counts hk).1 hr 2 1 (by decide) (by decide)
  norm_num [Jcost] at he
  linarith

theorem unique_calibration {κ κ₂ : ℝ} (hk : 0 < κ) (hl : 0 < κ₂)
    {F : ℝ → ℝ} (hr : ReportsNativeLinear F κ) (hs : ReportsNativeLinear F κ₂) :
    κ = κ₂ := by
  have h := (at_two hk hr).symm.trans (at_two hl hs)
  field_simp at h
  linarith

theorem normalized_by_two {κ : ℝ} (hk : 0 < κ) {F : ℝ → ℝ}
    (hr : ReportsNativeLinear F κ) (h : Bracketed F) :
    ∀ x, 0 < x → F x = 4 * F 2 * Jcost x := by
  rw [at_two hk hr]
  exact (exact_iff_bracketed hk hr).2 h

end

end RecognitionPhysics.Derivation.Foundation.LiteralCalibration
