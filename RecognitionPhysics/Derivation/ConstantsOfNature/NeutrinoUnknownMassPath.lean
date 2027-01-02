import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassRegion
import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUncalibratedIntervals

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUnknownMassPath

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoGapIntervals NeutrinoWeightRange NeutrinoMassRange
open NeutrinoIntervalWitnesses NeutrinoFeasibility NeutrinoUncalibratedIntervals
open NeutrinoMassDifferential

theorem extrema_order (s : SquaredSpectrum) : minimum s ≤ peak s :=
  (minimum_le s 0).trans (le_peak s 0)

theorem uncalibrated_iff (l u : Gaps) (L U : ℝ) (s : SquaredSpectrum) :
    Uncalibrated l u L U s ↔
      Allowed (closeBounds l u) s ∧ L ≤ U ∧ minimum s ≤ U ∧ L ≤ peak s := by
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨ha, hl, hu⟩ := (joint_iff l u w L U s).mp h
    exact ⟨ha, hl.trans hu,
      (mean_constant hw _).ge.trans ((endpoint_mono hw.2 (minimum_le s)).trans hu),
      hl.trans ((endpoint_mono hw.2 (le_peak s)).trans (mean_constant hw _).le)⟩
  · rintro ⟨ha, hlu, hl, hu⟩
    obtain ⟨i, hi⟩ := exists_minimum s
    obtain ⟨j, hj⟩ := exists_peak s
    let y := max L (minimum s)
    have hc : Continuous (fun r => endpointSquared (mix i j r) s) := by
      simp only [mix_endpoint]
      fun_prop
    have h0 : endpointSquared (mix i j 0) s = minimum s := by simp [mix_endpoint, hi]
    have h1 : endpointSquared (mix i j 1) s = peak s := by simp [mix_endpoint, hj]
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
      (show y ∈ Set.Icc _ _ from
        ⟨h0.le.trans (le_max_right _ _), (max_le hu (extrema_order s)).trans h1.ge⟩)
    exact ⟨mix i j r, mix_convex _ _ hr.1 hr.2, (joint_iff l u _ L U _).mpr
      ⟨ha, (le_max_left _ _).trans e.ge, e.le.trans (max_le hlu hl)⟩⟩

/-- Translate only when every component lies beyond the same endpoint. -/
def correction (L U : ℝ) (s : SquaredSpectrum) :=
  min 0 (U - minimum s) + max 0 (L - peak s)

def restore (L U : ℝ) (s : SquaredSpectrum) := shift s (correction L U s)

theorem correction_bounds {L U : ℝ} (hlu : L ≤ U) (hu : 0 ≤ U) (s : SquaredSpectrum)
    (hn : 0 ≤ minimum s) :
    0 ≤ minimum s + correction L U s ∧ minimum s + correction L U s ≤ U ∧
      L ≤ peak s + correction L U s := by
  have h := extrema_order s
  unfold correction
  have hm := min_le_left (0 : ℝ) (U - minimum s)
  have hb := min_le_right (0 : ℝ) (U - minimum s)
  have ht := le_max_left (0 : ℝ) (L - peak s)
  have hp := le_max_right (0 : ℝ) (L - peak s)
  rcases min_choice 0 (U - minimum s) with h1 | h1 <;>
    rcases max_choice 0 (L - peak s) with h2 | h2 <;>
    exact ⟨by linarith, by linarith, by linarith⟩

theorem restore_fits {l u : Gaps} {L U : ℝ} (hlu : L ≤ U) (hu : 0 ≤ U)
    {s : SquaredSpectrum} (hs : Allowed (closeBounds l u) s) :
    Uncalibrated l u L U (restore L U s) := by
  obtain ⟨i, hi⟩ := exists_minimum s
  obtain ⟨j, hj⟩ := exists_peak s
  obtain ⟨hn, hl, hr⟩ := correction_bounds hlu hu s (hi ▸ hs.1 i)
  rw [uncalibrated_iff]
  refine ⟨⟨fun k => ?_, ?_⟩, hlu, (minimum_le _ i).trans ?_, le_trans ?_ (le_peak _ j)⟩
  · unfold restore shift
    linarith only [hn, minimum_le s k]
  · intro a b
    change closeBounds l u a b ≤ gap (shift s (correction L U s)) a b
    rw [gap_shift]
    exact hs.2 a b
  · rw [restore, shift, hi]
    exact hl
  · rw [restore, shift, hj]
    exact hr

theorem restore_fixed {l u : Gaps} {L U : ℝ} {s : SquaredSpectrum}
    (hs : Uncalibrated l u L U s) : restore L U s = s := by
  obtain ⟨_, _, hl, hu⟩ := (uncalibrated_iff l u L U s).mp hs
  have hz : correction L U s = 0 := by
    rw [correction, min_eq_left (sub_nonneg.mpr hl), max_eq_left (sub_nonpos.mpr hu), add_zero]
  funext i
  rw [restore, shift, hz, add_zero]

theorem restore_continuous (L U : ℝ) : Continuous (restore L U) := by
  unfold restore correction shift peak minimum
  fun_prop

theorem uncalibrated_intermediate {l u : Gaps} {L U m : ℝ} {s t : SquaredSpectrum}
    (hs : Uncalibrated l u L U s) (ht : Uncalibrated l u L U t)
    (hl : massSum s ≤ m) (hu : m ≤ massSum t) :
    ∃ p, Uncalibrated l u L U p ∧ massSum p = m := by
  obtain ⟨_, hlu, hU⟩ := (uncalibrated_possible l u L U).mp ⟨s, hs⟩
  have hc : Continuous (fun r => massSum (restore L U (blend s t r))) :=
    massSum_continuous.comp ((restore_continuous L U).comp
      (show Continuous (blend s t) by unfold blend; fun_prop))
  have h0 : blend s t 0 = s := by ext i; simp [blend]
  have h1 : blend s t 1 = t := by ext i; simp [blend]
  have hit : m ∈ Set.Icc (massSum (restore L U (blend s t 0)))
      (massSum (restore L U (blend s t 1))) := by
    rw [h0, h1, restore_fixed hs, restore_fixed ht]
    exact ⟨hl, hu⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hit
  have ha := blend_allowed ((uncalibrated_iff l u L U s).mp hs).1
    ((uncalibrated_iff l u L U t).mp ht).1 hr.1 hr.2
  exact ⟨_, restore_fits hlu hU ha, he⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUnknownMassPath
