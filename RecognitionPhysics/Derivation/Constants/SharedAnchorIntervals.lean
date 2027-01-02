import RecognitionPhysics.Derivation.Constants.AnchorCoordinates

/-! Joint calibration of three closed positive intervals. Endpoint
comparisons are sufficient, with a witness even when the intervals touch. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility

structure Band where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  ordered : lo ≤ hi

def Band.Accepts (X : Band) (x : ℝ) : Prop := X.lo ≤ x ∧ x ≤ X.hi

theorem Band.positive {X : Band} {x : ℝ} (h : X.Accepts x) : 0 < x := X.pos.trans_le h.1

theorem product_band (X Y : Band) (r : ℝ) :
    (∃ x y, X.Accepts x ∧ Y.Accepts y ∧ x * y = r) ↔
    X.lo * Y.lo ≤ r ∧ r ≤ X.hi * Y.hi := by
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨mul_le_mul hx.1 hy.1 Y.pos.le (Band.positive hx).le,
      mul_le_mul hx.2 hy.2 (Band.positive hy).le (X.pos.trans_le X.ordered).le⟩
  · rintro ⟨hl, hu⟩
    have hh := Y.pos.trans_le Y.ordered
    let x := max X.lo (r / Y.hi)
    have hx : X.Accepts x :=
      ⟨le_max_left _ _, max_le X.ordered ((div_le_iff₀ hh).mpr hu)⟩
    have hp := Band.positive hx
    refine ⟨x, r / x, hx, ⟨?_, ?_⟩, mul_div_cancel₀ _ (ne_of_gt hp)⟩
    · rw [le_div_iff₀ hp, mul_comm, ← le_div_iff₀ Y.pos]
      exact max_le ((le_div_iff₀ Y.pos).mpr hl)
        (div_le_div_of_nonneg_left ((mul_pos X.pos Y.pos).le.trans hl) Y.pos Y.ordered)
    · rw [div_le_iff₀ hp, mul_comm, ← div_le_iff₀ hh]
      exact le_max_right _ _

/-- Exact projection of two anchor intervals onto the tick coordinate. -/
def possibleTicks (X Y : Band) : Band where
  lo := Real.sqrt (X.lo * Y.lo) / balancedRatio
  hi := Real.sqrt (X.hi * Y.hi) / balancedRatio
  pos := div_pos (Real.sqrt_pos.mpr (mul_pos X.pos Y.pos)) balance_pos
  ordered := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
    (mul_le_mul X.ordered Y.ordered Y.pos.le (X.pos.trans_le X.ordered).le)) balance_pos.le

theorem tick_iff (X Y : Band) (t : ℝ) :
    (∃ a, X.Accepts (actionRatio a) ∧ Y.Accepts (gravityRatio a) ∧ tickRatio a = t) ↔
      (possibleTicks X Y).Accepts t := by
  have h (ht : 0 < t) : (possibleTicks X Y).Accepts t ↔
      ∃ x y, X.Accepts x ∧ Y.Accepts y ∧ x * y = (balancedRatio * t) ^ 2 := by
    rw [product_band]
    have hu := mul_pos (X.pos.trans_le X.ordered) (Y.pos.trans_le Y.ordered)
    simp only [Band.Accepts, possibleTicks, div_le_iff₀ balance_pos, le_div_iff₀ balance_pos,
      mul_comm t balancedRatio, Real.sqrt_le_iff, Real.le_sqrt (mul_pos balance_pos ht).le hu.le,
      (mul_pos balance_pos ht).le, true_and]
  constructor
  · rintro ⟨a, hx, hy, rfl⟩
    exact (h (tick_pos a)).mpr ⟨_, _, hx, hy, product a⟩
  · intro hs
    have ht := Band.positive hs
    obtain ⟨x, y, hx, hy, he⟩ := (h ht).mp hs
    obtain ⟨a, ha, hg, htick⟩ := (triple_iff x y t).mpr
      ⟨Band.positive hx, Band.positive hy, ht, he⟩
    exact ⟨a, ha.symm ▸ hx, hg.symm ▸ hy, htick⟩

theorem three_bands (X Y T : Band) :
    (∃ a, X.Accepts (actionRatio a) ∧ Y.Accepts (gravityRatio a) ∧ T.Accepts (tickRatio a)) ↔
    X.lo * Y.lo ≤ (balancedRatio * T.hi) ^ 2 ∧
      (balancedRatio * T.lo) ^ 2 ≤ X.hi * Y.hi := by
  have h : (possibleTicks X Y).lo ≤ T.hi ∧ T.lo ≤ (possibleTicks X Y).hi ↔
      X.lo * Y.lo ≤ (balancedRatio * T.hi) ^ 2 ∧
      (balancedRatio * T.lo) ^ 2 ≤ X.hi * Y.hi := by
    have ht := T.pos.trans_le T.ordered
    have hu := mul_pos (X.pos.trans_le X.ordered) (Y.pos.trans_le Y.ordered)
    simp only [possibleTicks, div_le_iff₀ balance_pos, le_div_iff₀ balance_pos,
      mul_comm T.hi balancedRatio, mul_comm T.lo balancedRatio, Real.sqrt_le_iff,
      Real.le_sqrt (mul_pos balance_pos T.pos).le hu.le, (mul_pos balance_pos ht).le, true_and]
  rw [← h]
  constructor
  · rintro ⟨a, hx, hy, ht⟩
    have hs := (tick_iff X Y _).mp ⟨a, hx, hy, rfl⟩
    exact ⟨hs.1.trans ht.2, ht.1.trans hs.2⟩
  · rintro ⟨hl, hu⟩
    let t := max T.lo (possibleTicks X Y).lo
    have hs : (possibleTicks X Y).Accepts t :=
      ⟨le_max_right _ _, max_le hu (possibleTicks X Y).ordered⟩
    obtain ⟨a, hx, hy, ht⟩ := (tick_iff X Y t).mpr hs
    refine ⟨a, hx, hy, ?_⟩
    rw [ht]
    exact ⟨le_max_left _ _, max_le T.ordered hl⟩

end RecognitionPhysics.Derivation.Constants.JointCalibration

end
