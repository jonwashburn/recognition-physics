import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUnknownMassPath

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUnknownMassSum

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoGapIntervals NeutrinoIntervalWitnesses NeutrinoMassRange
open NeutrinoUncalibratedIntervals NeutrinoUnknownMassPath

def low (b : Gaps) (L : ℝ) (j : Fin 3) := pinLow b j (max (leastSquares b j) L)

def high (b : Gaps) (U : ℝ) (i : Fin 3) := pinHigh b i U

theorem low_le {b : Gaps} {s : SquaredSpectrum} {L : ℝ} {j : Fin 3}
    (ha : Allowed b s) (hl : L ≤ s j) : low b L j ≤ s := by
  have he := max_le (least_le ha j) hl
  intro i
  exact max_le (least_le ha i) (by linarith only [ha.2 i j, he])

theorem le_high {b : Gaps} {s : SquaredSpectrum} {U : ℝ} {i : Fin 3}
    (ha : Allowed b s) (hu : s i ≤ U) : s ≤ high b U i := by
  intro j
  unfold high pinHigh
  linarith only [ha.2 i j, hu]

theorem low_fits {l u : Gaps} {L U : ℝ} (hc : NoConflict l u) (hlu : L ≤ U)
    (j : Fin 3) (he : minimum (low (closeBounds l u) L j) ≤ U) :
    Uncalibrated l u L U (low (closeBounds l u) L j) := by
  obtain ⟨ha, hj⟩ := pinLow_allowed (closed_of_no_conflict hc)
    (le_max_left (leastSquares (closeBounds l u) j) L)
  rw [uncalibrated_iff]
  exact ⟨ha, hlu, he, (le_max_right _ _).trans (hj.ge.trans (le_peak _ j))⟩

theorem high_fits {l u : Gaps} {L U : ℝ} (hc : NoConflict l u) (hlu : L ≤ U)
    (i : Fin 3) (he : leastSquares (closeBounds l u) i ≤ U) :
    Uncalibrated l u L U (high (closeBounds l u) U i) := by
  obtain ⟨ha, hi⟩ := pinHigh_allowed (closed_of_no_conflict hc) he
  rw [uncalibrated_iff]
  exact ⟨ha, hlu, (minimum_le _ i).trans hi.le, hlu.trans (hi.ge.trans (le_peak _ i))⟩

/-- Three choices of j and three choices of i suffice. Only the sums of
    complete spectra enter these bounds. -/
theorem unknown_sum_iff (l u : Gaps) (L U m : ℝ) :
    (∃ s, Uncalibrated l u L U s ∧ massSum s = m) ↔
      NoConflict l u ∧ L ≤ U ∧
      (∃ j, minimum (low (closeBounds l u) L j) ≤ U ∧ massSum (low (closeBounds l u) L j) ≤ m) ∧
      (∃ i, leastSquares (closeBounds l u) i ≤ U ∧ m ≤ massSum (high (closeBounds l u) U i)) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hc, hlu, _⟩ := (uncalibrated_possible l u L U).mp ⟨s, hs⟩
    obtain ⟨ha, _, hl, hu⟩ := (uncalibrated_iff l u L U s).mp hs
    obtain ⟨j, hj⟩ := exists_peak s
    obtain ⟨i, hi⟩ := exists_minimum s
    have h1 := low_le ha (hu.trans hj.ge)
    have h2 := hi.le.trans hl
    exact ⟨hc, hlu, ⟨j, (minimum_le _ i).trans ((h1 i).trans h2), massSum_mono h1⟩,
      ⟨i, (least_le ha i).trans h2, massSum_mono (le_high ha h2)⟩⟩
  · rintro ⟨hc, hlu, ⟨j, hj, hl⟩, ⟨i, hi, hu⟩⟩
    exact uncalibrated_intermediate (low_fits hc hlu j hj) (high_fits hc hlu i hi) hl hu

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUnknownMassSum
