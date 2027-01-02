import RecognitionPhysics.Derivation.Foundation.GoldenThreshold

namespace RecognitionPhysics.Derivation.Foundation.GoldenVisibility

noncomputable section

open GoldenThreshold
open RecognitionPhysics.Foundation GoldenScaling ObservableComparisons
open CountBrackets OrderedCost LiteralCalibration CalibrationBand CalibrationExtremes

theorem golden_cost : NativeReporting.Jcost φ = φ - 3 / 2 := by
  have h : 0 < φ := zero_lt_one.trans phi_gt_one
  have hi : φ⁻¹ = φ - 1 := by
    field_simp
    nlinarith [phi_equation]
  rw [NativeReporting.Jcost, hi]
  ring

/-- Visibility for a specific additive join. The endpoint uses one common
    calibration and attains the precise error at which the join can disappear. -/
theorem visible_iff {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ha : s 2 = s 1 + s 0)
    {L U ε : ℝ} (hL : 0 < L) (ho : L ≤ U) (he : 0 ≤ ε) :
    (∀ F, Bracketed F → Varying F L U ε → Above F ε s) ↔
      U * ε < NativeReporting.Jcost (s 1 / s 0) := by
  have hu := hL.trans_le ho
  have hcut (x : ℝ) : ε < affineCost (2 / U) (-ε) x ↔
      U * ε < NativeReporting.Jcost x := by
    rw [affineCost]
    field_simp
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    obtain ⟨hf, hw⟩ := (endpoints hL ho he).1
    have hv := shared_varying (show U ∈ Set.Icc L U from ⟨ho, le_rfl⟩) hw
    have hb := (abs_le.mp (balance_bound hL hv)).2
    exact (hcut _).1 ((above_iff hb hs).1 (h _ (ordered_bracketed hf) hv)).2
  · intro h F hf hv
    have hb := (abs_le.mp (balance_bound hL hv)).2
    exact (above_iff hb hs).2 ⟨ha, ((hcut _).2 h).trans_le
      (envelope hL ho he hf hv _ (div_pos (hs 1) (hs 0))).1⟩

theorem golden_visibility (W : ClosedObservableFramework) (base : W.S)
    (hg : ∀ x, W.r (W.T x) = φ * W.r x)
    {L U ε : ℝ} (hL : 0 < L) (ho : L ≤ U) (he : 0 ≤ ε) :
    (∀ F, Bracketed F → Varying F L U ε → Above F ε (orbitLevels W base)) ↔
      U * ε < φ - 3 / 2 := by
  have hp := (orbitLevels_pos W base 0).ne.symm
  have h₁ : orbitLevels W base 1 = φ * orbitLevels W base 0 :=
    similarity_levels_succ hg base 0
  have ha : orbitLevels W base 2 = orbitLevels W base 1 + orbitLevels W base 0 := by
    rw [similarity_levels_pow hg base 2, phi_equation, h₁, add_one_mul]
  rw [visible_iff (orbitLevels_pos W base) ha hL ho he, h₁, mul_div_cancel_right₀ _ hp,
    golden_cost]

theorem golden_iff_above (W : ClosedObservableFramework) (e base : W.S)
    (hcomp : ReferenceComparisons W e) {F : ℝ → ℝ} {L U ε : ℝ}
    (hL : 0 < L) (ho : L ≤ U) (he : 0 ≤ ε) (hF : Bracketed F)
    (hr : Varying F L U ε) (hgap : U * ε < φ - 3 / 2) :
    (∀ x, W.r (W.T x) = φ * W.r x) ↔ Above F ε (orbitLevels W base) :=
  ⟨fun hg => (golden_visibility W base hg hL ho he).2 hgap F hF hr,
    golden_above W e base hcomp hL hr⟩

end

end RecognitionPhysics.Derivation.Foundation.GoldenVisibility
