import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoIntervalWitnesses
import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoSharedData

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoFeasibility

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoGapIntervals NeutrinoWeightTotal NeutrinoWeightRange
open NeutrinoIntervalWitnesses NeutrinoSharedData

def Joint (l u : Gaps) (w : Weights) (L U : ℝ) (s : SquaredSpectrum) : Prop :=
  (∀ i, 0 ≤ s i) ∧ Between l u s ∧ L ≤ endpointSquared w s ∧ endpointSquared w s ≤ U

theorem joint_iff (l u : Gaps) (w : Weights) (L U : ℝ) (s : SquaredSpectrum) :
    Joint l u w L U s ↔
      Allowed (closeBounds l u) s ∧ L ≤ endpointSquared w s ∧ endpointSquared w s ≤ U := by
  rw [Joint, close_iff, Allowed, and_assoc]

theorem joint_possible (l u : Gaps) {w : Weights} (hw : ∀ i, 0 ≤ w i) (L U : ℝ) :
    (∃ s, Joint l u w L U s) ↔ NoConflict l u ∧ L ≤ U ∧
      endpointSquared w (leastSquares (closeBounds l u)) ≤ U ∧
      (L ≤ endpointSquared w (leastSquares (closeBounds l u)) ∨ 0 < total w) := by
  let m := leastSquares (closeBounds l u)
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨ha, hl, hu⟩ := (joint_iff l u w L U s).mp hs
    refine ⟨no_conflict hs.2.1, hl.trans hu, (endpoint_mono hw (least_le ha)).trans hu, ?_⟩
    by_cases h : 0 < total w
    · exact Or.inr h
    · have hz (i : Fin 3) : w i = 0 := by
        apply le_antisymm _ (hw i)
        apply le_trans _ (le_of_not_gt h)
        unfold total
        exact Finset.single_le_sum (fun j _ => hw j) (Finset.mem_univ i)
      exact Or.inl (by simpa [endpointSquared, hz] using hl)
  · rintro ⟨hc, hlu, hm, ha⟩
    have h0 : Allowed (closeBounds l u) m := least_allowed (closed_of_no_conflict hc)
    rcases ha with hl | hp
    · exact ⟨m, (joint_iff l u w L U _).mpr ⟨h0, hl, hm⟩⟩
    · let a := (U - endpointSquared w m) / total w
      have hn : 0 ≤ a := div_nonneg (sub_nonneg.mpr hm) hp.le
      have hs : Allowed (closeBounds l u) (shift m a) := by
        refine ⟨fun i => add_nonneg (h0.1 i) hn, ?_⟩
        intro i j
        change closeBounds l u i j ≤ gap (shift m a) i j
        rw [gap_shift]
        exact h0.2 i j
      have he : endpointSquared w (shift m a) = U := by
        unfold a
        rw [endpoint_shift_total, mul_div_cancel₀ _ hp.ne.symm]
        ring
      exact ⟨_, (joint_iff l u w L U _).mpr ⟨hs, hlu.trans he.ge, he.le⟩⟩

/-- Exact test for one proposed squared mass. Both endpoint inequalities
    are evaluated at explicit extremal completions of the other coordinates. -/
def PossibleAt (l u : Gaps) (w : Weights) (L U : ℝ) (k : Fin 3) (x : ℝ) : Prop :=
  let b := closeBounds l u
  NoConflict l u ∧ L ≤ U ∧ leastSquares b k ≤ x ∧
    endpointSquared w (pinLow b k x) ≤ U ∧ L ≤ endpointSquared w (pinHigh b k x)

theorem coordinate_iff (l u : Gaps) {w : Weights} (hw : ∀ i, 0 ≤ w i) (L U : ℝ)
    (k : Fin 3) (x : ℝ) :
    (∃ s, Joint l u w L U s ∧ s k = x) ↔ PossibleAt l u w L U k x := by
  let b := closeBounds l u
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨ha, hl, hu⟩ := (joint_iff l u w L U s).mp hs
    exact ⟨no_conflict hs.2.1, hl.trans hu, least_le ha k,
      (endpoint_mono hw (pinLow_le ha k)).trans hu, hl.trans (endpoint_mono hw (le_pinHigh ha k))⟩
  · rintro ⟨hc, hlu, hx, hu, hl⟩
    have hb := closed_of_no_conflict hc
    obtain ⟨hp, he⟩ := pinLow_allowed hb hx
    have h : pinLow b k x ≤ pinHigh b k x := by
      have h0 := le_pinHigh hp k
      rw [he] at h0
      exact h0
    let y := max L (endpointSquared w (pinLow b k x))
    obtain ⟨s, hs, hx, hy⟩ := (pinned_exact hb hw k x y).mpr
      ⟨hx, le_max_right _ _, max_le hl (endpoint_mono hw h)⟩
    exact ⟨s, (joint_iff l u w L U s).mpr
      ⟨hs, (le_max_left _ _).trans hy.ge, hy.le.trans (max_le hlu hu)⟩, hx⟩

theorem mass_iff (l u : Gaps) {w : Weights} (hw : ∀ i, 0 ≤ w i) (L U : ℝ)
    (k : Fin 3) (m : ℝ) :
    (∃ s, Joint l u w L U s ∧ masses s k = m) ↔
      0 ≤ m ∧ PossibleAt l u w L U k (m ^ 2) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨Real.sqrt_nonneg _, (coordinate_iff l u hw L U k _).mp
      ⟨s, hs, (Real.sq_sqrt (hs.1 k)).symm⟩⟩
  · rintro ⟨hm, hp⟩
    obtain ⟨s, hs, he⟩ := (coordinate_iff l u hw L U k _).mpr hp
    exact ⟨s, hs, by rw [masses, he, Real.sqrt_sq hm]⟩

theorem compatible_iff (w : Weights) (ε δ y : ℝ) (d : Gaps) (s : SquaredSpectrum) :
    Compatible w ε δ y d s ↔
      Joint (fun i j => d i j - δ) (fun i j => d i j + δ) w (y - ε) (y + ε) s := by
  constructor
  · rintro ⟨hs, he, hg⟩
    rw [abs_le] at he
    refine ⟨hs, ?_, by linarith only [he], by linarith only [he]⟩
    intro i j
    have h := abs_le.mp (hg i j)
    constructor <;> linarith only [h]
  · rintro ⟨hs, hg, hl, hu⟩
    refine ⟨hs, abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩, ?_⟩
    intro i j
    exact abs_le.mpr ⟨by linarith only [(hg i j).1], by linarith only [(hg i j).2]⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoFeasibility
