import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightTotal
import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassRange

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoEndpointInterval

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoWeightTotal NeutrinoMassRange

def Fits (d : Gaps) (w : Weights) (L U : ℝ) (s : SquaredSpectrum) : Prop :=
  Matches d s ∧ L ≤ endpointSquared w s ∧ endpointSquared w s ≤ U

def lower (d : Gaps) (w : Weights) (L U : ℝ) :=
  max 0 (inferred d w (if 0 < total w then L else U))

def upper (d : Gaps) (w : Weights) (L U : ℝ) :=
  inferred d w (if 0 < total w then U else L)

theorem scalar_iff (d : Gaps) {w : Weights} (hw : total w ≠ 0) (L U a : ℝ) :
    (0 ≤ a ∧ L ≤ offset d w + total w * a ∧ offset d w + total w * a ≤ U) ↔
      lower d w L U ≤ a ∧ a ≤ upper d w L U := by
  unfold lower upper inferred
  rcases lt_or_gt_of_ne hw with hn | hp
  · rw [if_neg (not_lt.mpr hn.le), if_neg (not_lt.mpr hn.le), max_le_iff,
        div_le_iff_of_neg hn, le_div_iff_of_neg hn]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨⟨h, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h, h1⟩, h2⟩; exact ⟨h, by linarith, by linarith⟩
  · rw [if_pos hp, if_pos hp, max_le_iff, div_le_iff₀ hp, le_div_iff₀ hp]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨⟨h, by linarith⟩, by linarith⟩
    · rintro ⟨⟨h, h1⟩, h2⟩; exact ⟨h, by linarith, by linarith⟩

theorem known_range (d : Gaps) {w : Weights} (hw : total w ≠ 0) (L U : ℝ) :
    RangeSpec (Fits d w L U) d (lower d w L U) (upper d w L U) := by
  intro s
  constructor
  · rintro ⟨hm, hl, hu⟩
    obtain ⟨hd, h0, hs⟩ := (matches_iff d s).mp hm
    rw [hs, endpoint_ray] at hl hu
    obtain ⟨l, u⟩ := (scalar_iff d hw L U _).mp ⟨h0, hl, hu⟩
    exact ⟨hd, l, u, hs⟩
  · rintro ⟨hd, l, u, hs⟩
    obtain ⟨h0, hl, hu⟩ := (scalar_iff d hw L U _).mpr ⟨l, u⟩
    exact ⟨(matches_iff _ _).mpr ⟨hd, h0, hs⟩, by rw [hs, endpoint_ray]; exact hl,
      by rw [hs, endpoint_ray]; exact hu⟩

theorem unit_range (d : Gaps) {w : Weights} (hw : total w = 1) (L U : ℝ) :
    RangeSpec (Fits d w L U) d (max 0 (L - offset d w)) (U - offset d w) := by
  simpa only [lower, upper, inferred, hw, zero_lt_one, if_true, div_one] using
    known_range d (show total w ≠ 0 by rw [hw]; exact one_ne_zero) L U

theorem unit_possible (d : Gaps) {w : Weights} (hw : total w = 1) (L U : ℝ) :
    (∃ s, Fits d w L U s) ↔ Consistent d ∧ L ≤ U ∧ offset d w ≤ U := by
  rw [(unit_range d hw L U).possible, max_le_iff, sub_nonneg, sub_le_sub_iff_right]
  exact and_congr_right fun _ => and_comm

theorem blind_range (d : Gaps) {w : Weights} (hw : total w = 0)
    (L U : ℝ) (s : SquaredSpectrum) :
    Fits d w L U s ↔ Matches d s ∧ L ≤ offset d w ∧ offset d w ≤ U := by
  unfold Fits
  refine and_congr_right fun hm => ?_
  have he : endpointSquared w s = offset d w := by
    rw [((matches_iff _ _).mp hm).2.2, zero_total_blind hw]
  rw [he]

theorem blind_possible (d : Gaps) {w : Weights} (hw : total w = 0) (L U : ℝ) :
    (∃ s, Fits d w L U s) ↔ Consistent d ∧ L ≤ offset d w ∧ offset d w ≤ U := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hm, hl, hu⟩ := (blind_range d hw L U s).mp hs
    exact ⟨(possible_gaps d).mp ⟨s, hm⟩, hl, hu⟩
  · rintro ⟨hd, hl, hu⟩
    exact ⟨ray d 0, (blind_range d hw L U _).mpr ⟨matches_ray hd le_rfl, hl, hu⟩⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoEndpointInterval
