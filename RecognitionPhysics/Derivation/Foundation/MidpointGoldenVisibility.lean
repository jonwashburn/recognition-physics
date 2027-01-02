import RecognitionPhysics.Derivation.Foundation.SharpMidpointError

/-! Sharp golden-join visibility when the count error and the geometric
midpoint error are distinct. The level relation and the reference comparisons
are unchanged. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

open GoldenThreshold GoldenVisibility
open RecognitionPhysics.Foundation.GoldenScaling
open RecognitionPhysics.Foundation.ObservableComparisons

theorem phi_detected {L U ε δ : ℝ} (hL : 0 < L) (ho : L ≤ U) (he : 0 ≤ ε)
    (hd : 0 ≤ δ) :
    (∀ F, Varying F L U ε → Midpoint F δ → BoundedAtBalance F → ε < F φ) ↔
    U * (ε + δ) < φ - 3 / 2 := by
  have hU := hL.trans_le ho
  have hcut : ε < 2 / U * RecognitionPhysics.Foundation.NativeReporting.Jcost φ - ε - 2 * δ ↔ U * (ε + δ) < φ - 3 / 2 := by
    rw [golden_cost]
    field_simp
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    have hh := h _ (shared_varying ⟨ho, le_rfl⟩ (dip_counts hU he δ))
      (dip_midpoint hU hd ε) (dip_cap U ε hd)
    rw [dip_at_phi] at hh
    exact hcut.mp hh
  · intro h F hr hm hb
    have hl := (interval_recovery hL ho he hr hm hb φ (zero_lt_one.trans phi_gt_one)).1
    linarith [hcut.mpr h]

theorem midpoint_visibility (W : ClosedObservableFramework) (base : W.S)
    (hg : ∀ x, W.r (W.T x) = φ * W.r x)
    {L U ε δ : ℝ} (hL : 0 < L) (ho : L ≤ U) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    (∀ F, Varying F L U ε → Midpoint F δ → BoundedAtBalance F →
      Above F ε (orbitLevels W base)) ↔ U * (ε + δ) < φ - 3 / 2 := by
  have hp := (orbitLevels_pos W base 0).ne.symm
  have h₁ : orbitLevels W base 1 = φ * orbitLevels W base 0 :=
    similarity_levels_succ hg base 0
  have ha : orbitLevels W base 2 = orbitLevels W base 1 + orbitLevels W base 0 := by
    rw [similarity_levels_pow hg base 2, phi_equation, h₁, add_one_mul]
  have hiff (F : ℝ → ℝ) (hr : Varying F L U ε) :
      Above F ε (orbitLevels W base) ↔ ε < F φ := by
    have hh := (abs_le.mp (balance_bound hL hr)).2
    rw [above_iff hh (orbitLevels_pos W base), h₁, mul_div_cancel_right₀ _ hp]
    exact and_iff_right (by rw [← h₁]; exact ha)
  rw [← phi_detected hL ho he hd]
  constructor
  · exact fun h F hr hm hb => (hiff F hr).mp (h F hr hm hb)
  · exact fun h F hr hm hb => (hiff F hr).mpr (h F hr hm hb)

theorem midpoint_golden_iff (W : ClosedObservableFramework) (e base : W.S)
    (hcomp : ReferenceComparisons W e) {F : ℝ → ℝ} {L U ε δ : ℝ}
    (hL : 0 < L) (ho : L ≤ U) (he : 0 ≤ ε) (hd : 0 ≤ δ)
    (hr : Varying F L U ε) (hm : Midpoint F δ) (hb : BoundedAtBalance F)
    (hgap : U * (ε + δ) < φ - 3 / 2) :
    (∀ x, W.r (W.T x) = φ * W.r x) ↔ Above F ε (orbitLevels W base) :=
  ⟨fun hg => (midpoint_visibility W base hg hL ho he hd).mpr hgap F hr hm hb,
    golden_above W e base hcomp hL hr⟩

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
