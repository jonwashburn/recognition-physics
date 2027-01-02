import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoFeasibility

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUncalibratedIntervals

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoGapIntervals NeutrinoWeightTotal NeutrinoWeightRange
open NeutrinoIntervalWitnesses NeutrinoFeasibility

def Uncalibrated (l u : Gaps) (L U : ℝ) (s : SquaredSpectrum) : Prop :=
  ∃ w, ConvexWeights w ∧ Joint l u w L U s

def peak (s : SquaredSpectrum) := -minimum (fun i => -s i)

theorem le_peak (s : SquaredSpectrum) (i : Fin 3) : s i ≤ peak s :=
  le_neg.mpr (minimum_le (fun j => -s j) i)

theorem exists_peak (s : SquaredSpectrum) : ∃ i, s i = peak s := by
  obtain ⟨i, h⟩ := exists_minimum (fun j => -s j)
  exact ⟨i, by unfold peak; rw [← h, neg_neg]⟩

theorem mean_constant {w : Weights} (hw : ConvexWeights w) (x : ℝ) :
    endpointSquared w (fun _ => x) = x := by
  rw [endpointSquared, ← Finset.sum_mul, ← total, hw.1, one_mul]

theorem least_zero {b : Gaps} (hb : ClosedBounds b) : minimum (leastSquares b) = 0 := by
  let s := leastSquares b
  have hs : Allowed b s := least_allowed hb
  have h : Allowed b (shift s (-minimum s)) := by
    refine ⟨fun i => by unfold shift; linarith only [minimum_le s i], ?_⟩
    intro i j
    change b i j ≤ gap (shift s (-minimum s)) i j
    rw [gap_shift]
    exact hs.2 i j
  obtain ⟨i, he⟩ := exists_minimum s
  have hl : s i ≤ s i + -minimum s := least_le h i
  change minimum s = 0
  linarith only [hl, hs.1 i, he]

theorem uncalibrated_possible (l u : Gaps) (L U : ℝ) :
    (∃ s, Uncalibrated l u L U s) ↔ NoConflict l u ∧ L ≤ U ∧ 0 ≤ U := by
  constructor
  · rintro ⟨s, w, hw, hs⟩
    have he : 0 ≤ endpointSquared w s := by
      unfold endpointSquared
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.2 i) (hs.1 i)
    exact ⟨no_conflict hs.2.1, hs.2.2.1.trans hs.2.2.2, he.trans hs.2.2.2⟩
  · rintro ⟨hc, hlu, hu⟩
    obtain ⟨i, hi⟩ := exists_minimum (leastSquares (closeBounds l u))
    have hw := mix_convex i i le_rfl zero_le_one
    have hz := least_zero (closed_of_no_conflict hc)
    obtain ⟨s, hs⟩ := (joint_possible l u hw.2 L U).mpr
      ⟨hc, hlu, by rw [mix_endpoint, hi, hz, mul_zero, mul_zero, add_zero]; exact hu,
        Or.inr (by rw [hw.1]; exact zero_lt_one)⟩
    exact ⟨s, _, hw, hs⟩

/-- Interpolate both the spectrum and the weights, preserving one pinned mass. -/
theorem moving_mean {b : Gaps} {s t : SquaredSpectrum} (hs : Allowed b s) (ht : Allowed b t)
    {k i j : Fin 3} {x y : ℝ} (h1 : s k = x) (h2 : t k = x) (hl : s i ≤ y) (hu : y ≤ t j) :
    ∃ p w, Allowed b p ∧ p k = x ∧ ConvexWeights w ∧ endpointSquared w p = y := by
  have hc : Continuous (fun r => endpointSquared (mix i j r) (blend s t r)) := by
    simp only [mix_endpoint, blend]
    fun_prop
  have e0 : endpointSquared (mix i j 0) (blend s t 0) = s i := by simp [mix_endpoint, blend]
  have e1 : endpointSquared (mix i j 1) (blend s t 1) = t j := by simp [mix_endpoint, blend]
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show y ∈ Set.Icc _ _ from ⟨e0.le.trans hl, hu.trans e1.ge⟩)
  exact ⟨_, _, blend_allowed hs ht hr.1 hr.2, by rw [blend, h1, h2]; ring,
    mix_convex i j hr.1 hr.2, e⟩

theorem uncalibrated_at (l u : Gaps) (L U : ℝ) (k : Fin 3) (x : ℝ) :
    (∃ s, Uncalibrated l u L U s ∧ s k = x) ↔
      NoConflict l u ∧ L ≤ U ∧ leastSquares (closeBounds l u) k ≤ x ∧
      minimum (pinLow (closeBounds l u) k x) ≤ U ∧
      L ≤ peak (pinHigh (closeBounds l u) k x) := by
  let b := closeBounds l u
  constructor
  · rintro ⟨s, ⟨w, hw, hs⟩, rfl⟩
    obtain ⟨hc, hlu, hx, hl, hu⟩ := (coordinate_iff l u hw.2 L U k (s k)).mp ⟨s, hs, rfl⟩
    refine ⟨hc, hlu, hx, ?_, ?_⟩
    · exact (mean_constant hw _).ge.trans ((endpoint_mono hw.2 (minimum_le _)).trans hl)
    · exact hu.trans ((endpoint_mono hw.2 (le_peak _)).trans (mean_constant hw _).le)
  · rintro ⟨hc, hlu, hx, hl, hu⟩
    have hb := closed_of_no_conflict hc
    obtain ⟨hs, h1⟩ := pinLow_allowed hb hx
    obtain ⟨ht, h2⟩ := pinHigh_allowed hb hx
    let s := pinLow b k x
    let t := pinHigh b k x
    obtain ⟨i, hi⟩ := exists_minimum s
    obtain ⟨j, hj⟩ := exists_peak t
    have hst : s i ≤ t j := hi.le.trans
      ((minimum_le s k).trans (h1.le.trans (h2.ge.trans ((le_peak t k).trans hj.ge))))
    obtain ⟨p, w, hp, he, hw, hy⟩ := moving_mean hs ht h1 h2 (le_max_right L (s i))
      (max_le (hu.trans hj.ge) hst)
    exact ⟨p, ⟨w, hw, (joint_iff l u w L U p).mpr
      ⟨hp, (le_max_left _ _).trans hy.ge, hy.le.trans (max_le hlu (hi.le.trans hl))⟩⟩, he⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUncalibratedIntervals
