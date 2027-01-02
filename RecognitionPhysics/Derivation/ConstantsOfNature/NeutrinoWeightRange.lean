import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightTotal

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightRange

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoWeightTotal

def ConvexWeights (w : Weights) : Prop := total w = 1 ∧ ∀ i, 0 ≤ w i

def spread (d : Gaps) := -minimum (fun i => -shape d i)

theorem shape_le (d : Gaps) (i : Fin 3) : shape d i ≤ spread d := by
  have h := minimum_le (fun j => -shape d j) i
  unfold spread
  exact le_neg.mpr h

theorem spread_nonneg (d : Gaps) : 0 ≤ spread d :=
  (shape_nonneg d 0).trans (shape_le d 0)

theorem exists_spread (d : Gaps) : ∃ i, shape d i = spread d := by
  obtain ⟨i, h⟩ := exists_minimum (fun j => -shape d j)
  exact ⟨i, by unfold spread; rw [← h, neg_neg]⟩

theorem flat_iff {d : Gaps} (hd : Consistent d) :
    spread d = 0 ↔ ∀ i j, d i j = 0 := by
  constructor
  · intro hr i j
    have hz (k : Fin 3) : shape d k = 0 :=
      le_antisymm ((shape_le d k).trans hr.le) (shape_nonneg d k)
    rw [← shape_gap hd i j, gap, hz, hz, sub_self]
  · intro h
    obtain ⟨i, hi⟩ := exists_spread d
    obtain ⟨j, hj⟩ := exists_zero d
    have hg := shape_gap hd i j
    rw [gap, hi, hj, h, sub_zero] at hg
    exact hg

def mix (i j : Fin 3) (r : ℝ) : Weights :=
  fun k => (if k = i then 1 - r else 0) + (if k = j then r else 0)

theorem mix_total (i j : Fin 3) (r : ℝ) : total (mix i j r) = 1 := by
  simp [total, mix, Finset.sum_add_distrib]

theorem mix_endpoint (i j : Fin 3) (r : ℝ) (s : SquaredSpectrum) :
    endpointSquared (mix i j r) s = (1 - r) * s i + r * s j := by
  simp [endpointSquared, mix, add_mul, ite_mul, Finset.sum_add_distrib]

theorem mix_convex (i j : Fin 3) {r : ℝ} (hl : 0 ≤ r) (hu : r ≤ 1) :
    ConvexWeights (mix i j r) := by
  refine ⟨mix_total i j r, fun k => ?_⟩
  unfold mix
  split_ifs <;> linarith

theorem offset_bounds (d : Gaps) {w : Weights} (hw : ConvexWeights w) :
    0 ≤ offset d w ∧ offset d w ≤ spread d := by
  constructor
  · unfold offset endpointSquared
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.2 i) (shape_nonneg d i)
  · unfold offset endpointSquared
    calc
      ∑ i, w i * shape d i ≤ ∑ i, w i * spread d :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (shape_le d i) (hw.2 i)
      _ = spread d := by rw [← Finset.sum_mul, ← total, hw.1, one_mul]

theorem offset_iff (d : Gaps) (x : ℝ) :
    (∃ w, ConvexWeights w ∧ offset d w = x) ↔ 0 ≤ x ∧ x ≤ spread d := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact offset_bounds d hw
  · rintro ⟨hl, hu⟩
    obtain ⟨i, hi⟩ := exists_zero d
    obtain ⟨j, hj⟩ := exists_spread d
    rcases (spread_nonneg d).eq_or_lt with he | hp
    · have hx := le_antisymm (hu.trans he.ge) hl
      refine ⟨mix i j 0, mix_convex i j le_rfl zero_le_one, ?_⟩
      simp only [offset, mix_endpoint, hi, mul_zero, zero_mul, add_zero, hx]
    · refine ⟨mix i j (x / spread d),
        mix_convex i j (div_nonneg hl hp.le) ((div_le_one hp).mpr hu), ?_⟩
      rw [offset, mix_endpoint, hi, hj, mul_zero, zero_add, div_mul_cancel₀ _ hp.ne.symm]

/-- Without sign restrictions, normalization alone permits arbitrary offsets
    as soon as the three squared masses are not all equal. -/
theorem signed_any {d : Gaps} (hd : 0 < spread d) (a y : ℝ) :
    ∃ w, total w = 1 ∧ endpointSquared w (ray d a) = y := by
  obtain ⟨i, hi⟩ := exists_zero d
  obtain ⟨j, hj⟩ := exists_spread d
  refine ⟨mix i j ((y - a) / spread d), mix_total _ _ _, ?_⟩
  rw [endpoint_ray, mix_total, one_mul, offset, mix_endpoint, hi, hj,
    mul_zero, zero_add, div_mul_cancel₀ _ hd.ne.symm]
  ring

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightRange
