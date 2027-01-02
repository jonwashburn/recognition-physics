import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoEndpointInterval
import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightRange

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUnknownWeights

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoWeightTotal NeutrinoWeightRange NeutrinoEndpointInterval
open NeutrinoMassRange

/-- The individual weights are unavailable, so the feasible set is the union
    over all nonnegative triples that sum to one. -/
def Unknown (d : Gaps) (L U : ℝ) (s : SquaredSpectrum) : Prop :=
  ∃ w, ConvexWeights w ∧ Fits d w L U s

theorem unknown_range (d : Gaps) {L U : ℝ} (hlu : L ≤ U) :
    RangeSpec (Unknown d L U) d (max 0 (L - spread d)) U := by
  intro s
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨hd, hl, hu, hs⟩ := (unit_range d hw.1 L U s).mp h
    obtain ⟨hz, hr⟩ := offset_bounds d hw
    rw [max_le_iff] at hl
    exact ⟨hd, max_le hl.1 (by linarith only [hr, hl.2]), by linarith only [hz, hu], hs⟩
  · rintro ⟨hd, hl, hu, hs⟩
    rw [max_le_iff] at hl
    let x := max 0 (L - minimum s)
    have hx : 0 ≤ x := le_max_left _ _
    have hr : x ≤ spread d := max_le (spread_nonneg _) (by linarith only [hl.2])
    obtain ⟨w, hw, he⟩ := (offset_iff d x).mpr ⟨hx, hr⟩
    refine ⟨w, hw, (unit_range d hw.1 L U s).mpr ⟨hd, ?_, ?_, hs⟩⟩
    · have h : L - minimum s ≤ x := le_max_right _ _
      exact max_le hl.1 (by linarith only [he, h])
    · have h : x ≤ U - minimum s := max_le (by linarith only [hu]) (by linarith only [hlu])
      linarith only [he, h]

theorem unknown_possible (d : Gaps) (L U : ℝ) :
    (∃ s, Unknown d L U s) ↔ Consistent d ∧ L ≤ U ∧ 0 ≤ U := by
  constructor
  · rintro ⟨s, w, hw, hs⟩
    obtain ⟨hd, hlu, hu⟩ := (unit_possible d hw.1 L U).mp ⟨s, hs⟩
    exact ⟨hd, hlu, (offset_bounds d hw).1.trans hu⟩
  · rintro ⟨hd, hlu, hu⟩
    exact (unknown_range d hlu).possible.mpr
      ⟨hd, max_le hu ((sub_le_self L (spread_nonneg d)).trans hlu)⟩

theorem unknown_unique_exact (d : Gaps) (y : ℝ) :
    (∃! s, Unknown d y y s) ↔ Consistent d ∧ 0 ≤ y ∧ (y = 0 ∨ ∀ i j, d i j = 0) := by
  rw [(unknown_range d (le_refl y)).unique]
  constructor
  · rintro ⟨hd, he⟩
    refine ⟨hd, (le_max_left _ _).trans he.le, ?_⟩
    rcases max_choice 0 (y - spread d) with h | h
    · exact Or.inl (he.symm.trans h)
    · exact Or.inr ((flat_iff hd).mp (by linarith only [he, h]))
  · rintro ⟨hd, hy, h⟩
    refine ⟨hd, ?_⟩
    rcases h with h | h
    · rw [h, max_eq_left]
      linarith only [spread_nonneg d]
    · rw [(flat_iff hd).mpr h, sub_zero, max_eq_right hy]

theorem unknown_ambiguity {d : Gaps} (hd : Consistent d) (hr : 0 < spread d)
    {y : ℝ} (hy : 0 < y) :
    ∃ s t, Unknown d y y s ∧ Unknown d y y t ∧ ∀ i, s i < t i := by
  let a := max 0 (y - spread d)
  have ha : a < y := max_lt hy (sub_lt_self y hr)
  have h := unknown_range d (le_refl y)
  refine ⟨ray d a, ray d y, (h.at_ray a).mpr ⟨hd, le_rfl, ha.le⟩,
    (h.at_ray y).mpr ⟨hd, ha.le, le_rfl⟩, fun i => ?_⟩
  exact add_lt_add_right ha _

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoUnknownWeights
