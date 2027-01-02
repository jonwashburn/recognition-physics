import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapRay

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightTotal

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay

abbrev Weights := Fin 3 → ℝ

def total (w : Weights) : ℝ := ∑ i, w i

def offset (d : Gaps) (w : Weights) := endpointSquared w (shape d)

theorem endpoint_shift_total (w : Weights) (s : SquaredSpectrum) (a : ℝ) :
    endpointSquared w (shift s a) = endpointSquared w s + total w * a := by
  simp only [endpointSquared, shift, total, mul_add, Finset.sum_add_distrib, Finset.sum_mul]

theorem endpoint_ray (d : Gaps) (w : Weights) (a : ℝ) :
    endpointSquared w (ray d a) = offset d w + total w * a :=
  endpoint_shift_total _ _ _

theorem unit_response_iff (w : Weights) :
    (∀ s a, endpointSquared w (shift s a) = endpointSquared w s + a) ↔ total w = 1 := by
  constructor
  · intro h
    have e := h (fun _ => 0) 1
    rw [endpoint_shift_total, mul_one] at e
    exact add_left_cancel e
  · intro h s a
    exact endpoint_shift w s a h

theorem zero_total_blind {w : Weights} (hw : total w = 0) (d : Gaps) (a : ℝ) :
    endpointSquared w (ray d a) = offset d w := by
  rw [endpoint_ray, hw, zero_mul, add_zero]

def inferred (d : Gaps) (w : Weights) (y : ℝ) := (y - offset d w) / total w

theorem exact_inverse (d : Gaps) {w : Weights} (hw : total w ≠ 0)
    (y : ℝ) (s : SquaredSpectrum) :
    Matches d s ∧ endpointSquared w s = y ↔
      Consistent d ∧ 0 ≤ inferred d w y ∧ s = ray d (inferred d w y) := by
  constructor
  · rintro ⟨hm, he⟩
    obtain ⟨hd, ha, hs⟩ := (matches_iff _ _).mp hm
    have h : minimum s = inferred d w y := by
      rw [hs, endpoint_ray] at he
      rw [inferred, eq_div_iff hw, mul_comm]
      linarith only [he]
    rw [← h]
    exact ⟨hd, ha, hs⟩
  · rintro ⟨hd, ha, rfl⟩
    refine ⟨matches_ray hd ha, ?_⟩
    rw [endpoint_ray, inferred, mul_div_cancel₀ _ hw]
    ring

theorem unique_exact_iff (d : Gaps) (w : Weights) (y : ℝ) :
    (∃! s, Matches d s ∧ endpointSquared w s = y) ↔
      Consistent d ∧ total w ≠ 0 ∧ 0 ≤ inferred d w y := by
  constructor
  · rintro ⟨s, ⟨hm, he⟩, hu⟩
    obtain ⟨hd, _, hs⟩ := (matches_iff _ _).mp hm
    have hw : total w ≠ 0 := by
      intro hz
      rw [hs, zero_total_blind hz] at he
      have h (a : ℝ) (ha : 0 ≤ a) : ray d a = s :=
        hu _ ⟨matches_ray hd ha, (zero_total_blind hz d a).trans he⟩
      exact zero_ne_one (ray_injective d ((h 0 le_rfl).trans (h 1 zero_le_one).symm))
    exact ⟨hd, hw, ((exact_inverse d hw y s).mp ⟨hm, he⟩).2.1⟩
  · rintro ⟨hd, hw, ha⟩
    exact ⟨ray d (inferred d w y), (exact_inverse d hw y _).mpr ⟨hd, ha, rfl⟩,
      fun s h => ((exact_inverse d hw y s).mp h).2.2⟩

theorem identifies_iff {d : Gaps} (hd : Consistent d) (w : Weights) :
    (∀ s t, Matches d s → Matches d t → endpointSquared w s = endpointSquared w t →
      s = t) ↔ total w ≠ 0 := by
  constructor
  · intro h hz
    have eq := h (ray d 0) (ray d 1) (matches_ray hd le_rfl) (matches_ray hd zero_le_one)
      ((zero_total_blind hz d 0).trans (zero_total_blind hz d 1).symm)
    exact zero_ne_one (ray_injective d eq)
  · intro hw s t hs ht he
    exact ((exact_inverse d hw (endpointSquared w t) s).mp ⟨hs, he⟩).2.2.trans
      ((exact_inverse d hw (endpointSquared w t) t).mp ⟨ht, rfl⟩).2.2.symm

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightTotal
