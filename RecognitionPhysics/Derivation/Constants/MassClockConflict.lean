import RecognitionPhysics.Derivation.Constants.MassClockFrontier

/-!
# Pairwise consistency does not suffice

Take the tick selected by unit action and gravity ratios. Compare that tick
with the sharp mass fit at a positive anchor tolerance up to the published
threshold. Each pair among these three requirements is realizable, yet all
three cannot share a calibration.
-/

namespace RecognitionPhysics.Derivation.Constants.MassClockConflict

noncomputable section

open RSNativeUnits NativeScaleCompatibility MassCalibrationRatios JointCalibration AnchorMassCoordinates MassBudget MassBudgetProton MassBudgetWinner

def massTargets (a : ExternalCalibration) (t : ℝ) : Prop :=
  ∃ e p m, CalibratedFit a e p m t

def matchedTick := 1 / balancedRatio

def requiredTick (d : ℝ) := Real.sqrt (1 - d ^ 2) / balancedRatio

theorem matched_pos : 0 < matchedTick := div_pos one_pos balance_pos

theorem unit_anchors : ∃ a, actionRatio a = 1 ∧ gravityRatio a = 1 ∧
    tickRatio a = matchedTick := by
  apply (triple_iff _ _ _).mpr
  exact ⟨one_pos, one_pos, matched_pos, by
    rw [matchedTick, mul_div_cancel₀ _ (ne_of_gt balance_pos), one_mul, one_pow]⟩

theorem forced {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold) {a : ExternalCalibration}
    (hb : Budget a d) (hm : massTargets a (MassFrontier.optimum d)) :
    tickRatio a = requiredTick d := by
  obtain ⟨e,p,m,h⟩ := hm
  rw [MassFrontier.optimum, min_eq_left hu] at h
  obtain ⟨_, ha, hg, _⟩ := edge_unique hd hu hb h le_rfl
  have he : 1 - d ^ 2 = (balancedRatio * tickRatio a) ^ 2 := by
    rw [← product, ha, hg]
    ring
  rw [requiredTick, he, Real.sqrt_sq (mul_pos balance_pos (tick_pos a)).le,
    mul_div_cancel_left₀ _ (ne_of_gt balance_pos)]

theorem at_optimum {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold) :
    ∃! a, Budget a d ∧ massTargets a (MassFrontier.optimum d) := by
  rw [MassFrontier.optimum, min_eq_left hu]
  exact minimizer hd hu

theorem optimum_tick_iff {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ threshold) (T : Band) :
    (∃ a, Budget a d ∧ massTargets a (MassFrontier.optimum d) ∧ T.Accepts (tickRatio a)) ↔
    T.Accepts (requiredTick d) := by
  constructor
  · rintro ⟨a, ha, hm, ht⟩
    rwa [forced hd hu ha hm] at ht
  · intro ht
    obtain ⟨a,⟨ha,hm⟩,_⟩ := at_optimum hd hu
    exact ⟨a,ha,hm, by rwa [forced hd hu ha hm]⟩

theorem required_lt {d : ℝ} (hd : 0 < d) : requiredTick d < matchedTick := by
  rw [requiredTick, matchedTick, div_lt_div_iff_of_pos_right balance_pos]
  rcases le_total (1 - d ^ 2) 0 with h|h
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    exact one_pos
  · rw [Real.sqrt_lt h zero_le_one, one_pow]
    exact sub_lt_self _ (sq_pos_of_pos hd)

theorem change_tick {a : ExternalCalibration} {t r : ℝ} (hr : 0 < r)
    (hm : massTargets a t) : ∃ b, tickRatio b = r ∧ massTargets b t := by
  obtain ⟨b, ⟨hz, ht⟩, _⟩ := unique_mass_tick (origin_pos a) hr
  obtain ⟨e,p,m,h⟩ := hm
  rw [coordinates] at h
  exact ⟨b,ht,e,p,m, by rwa [coordinates, hz]⟩

/-- All three pairwise projections contain the supplied point. -/
theorem pairwise {d : ℝ} (hd : 0 < d) (hu : d ≤ threshold) :
    (∃ a, Budget a d ∧ tickRatio a = matchedTick) ∧
    (∃ a, Budget a d ∧ massTargets a (MassFrontier.optimum d)) ∧
    (∃ a, tickRatio a = matchedTick ∧ massTargets a (MassFrontier.optimum d)) ∧
    ¬ (∃ a, Budget a d ∧ tickRatio a = matchedTick ∧
      massTargets a (MassFrontier.optimum d)) := by
  obtain ⟨a,ha,hg,ht⟩ := unit_anchors
  obtain ⟨b,⟨hb,hm⟩,_⟩ := at_optimum hd.le hu
  have hba : Budget a d := by
    simp [Budget, MassShape.Band, ha, hg, hd.le]
  refine ⟨⟨a,hba,ht⟩,⟨b,hb,hm⟩,change_tick matched_pos hm,?_⟩
  rintro ⟨c,hc,he,hf⟩
  exact (required_lt hd).ne ((forced hd.le hu hc hf).symm.trans he)

theorem threshold_tick_bounds :
    2.939 < requiredTick threshold ∧ requiredTick threshold < 2.941 := by
  have hl := threshold_bounds.1
  have hu := threshold_bounds.2
  have hp : 0 ≤ 1 - threshold ^ 2 := by nlinarith
  have bl := balanced_interval.1
  have bu := balanced_interval.2
  rw [requiredTick, lt_div_iff₀ balance_pos, div_lt_iff₀ balance_pos,
    Real.lt_sqrt (by positivity), Real.sqrt_lt hp (by positivity)]
  constructor <;> nlinarith

/-- At the least anchor budget attaining the unrestricted mass floor,
the tick is forced even though all three integer indices were free. -/
theorem floor_tick :
    ∃! a, Budget a threshold ∧ massTargets a MassShape.floorError ∧
      tickRatio a = requiredTick threshold := by
  obtain ⟨a, ⟨ha,hm⟩, hu⟩ := at_optimum threshold_pos.le le_rfl
  rw [← MassFrontier.saturated (show threshold ≤ threshold from le_rfl)]
  exact ⟨a,⟨ha,hm,forced threshold_pos.le le_rfl ha hm⟩,fun b hb => hu b ⟨hb.1,hb.2.1⟩⟩

end
end RecognitionPhysics.Derivation.Constants.MassClockConflict
