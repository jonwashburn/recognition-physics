import RecognitionPhysics.Derivation.Quantum.QubitEnvelope

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

theorem cosine_tight : 7/10 < cosine ∧ cosine < 71/100 := by
  constructor <;> nlinarith only [cosine_sq,cosine_pos]

theorem polygon_low {q : ℝ} (h : q ≤ 1/3) : polygon q = (3-q)/4 := by
  obtain ⟨hl,hu⟩ := cosine_tight
  apply min_eq_left
  refine le_min ?_ ?_
  · apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<4) (by linarith)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ 1-3*q by linarith) (show 0 ≤ 1-cosine by linarith)]
  · apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<4) (by linarith)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ 1-3*q by linarith) (show 0 ≤ 1+cosine by linarith),hl]

theorem polygon_middle {q : ℝ} (h : 1/3 ≤ q) (k : q ≤ cosine) :
    polygon q = (4*cosine-1-q)/(6*cosine-2) := by
  obtain ⟨hl,hu⟩ := cosine_tight
  unfold polygon
  rw [min_eq_left (a := (4*cosine-1-q)/(6*cosine-2)) ?_]
  · apply min_eq_right
    apply (div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ)<4)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ 3*q-1 by linarith) (show 0 ≤ 1-cosine by linarith)]
  · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ cosine-q by linarith) (show 0 ≤ 2*cosine-1 by linarith)]

theorem polygon_high {q : ℝ} (h : cosine ≤ q) :
    polygon q = (1-q)/(2-2*cosine) := by
  obtain ⟨hl,hu⟩ := cosine_tight
  unfold polygon
  rw [min_eq_right (a := (4*cosine-1-q)/(6*cosine-2)) ?_]
  · apply min_eq_right
    apply (div_le_div_iff₀ (by linarith) (by norm_num : (0:ℝ)<4)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ q-cosine by linarith) (show 0 ≤ 1+cosine by linarith),
      cosine_sq,hu]
  · apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ q-cosine by linarith) (show 0 ≤ 2*cosine-1 by linarith)]


theorem improves_middle {D : ℝ} (hl : 1/2 ≤ |1-D|) (hu : |1-D| < cosine) :
    envelope D < polygon |1-D| := by
  let q := |1-D|
  change 1/2 ≤ q at hl
  change q < cosine at hu
  obtain ⟨hc,hd⟩ := cosine_tight
  dsimp only [envelope]
  rw [if_pos hu.le,polygon_middle (by linarith : 1/3 ≤ q) hu.le]
  have hp : 0 < 6*cosine-2 := by linarith
  have hq : 0 < 2-q*q := by nlinarith
  apply max_lt
  · apply lt_of_le_of_lt (b := 1/2)
    · exact (div_le_iff₀ hq).mpr (by nlinarith)
    · exact (lt_div_iff₀ hp).mpr (by linarith)
  · have hr : cosine ≤ q/cosine :=
      (le_div_iff₀ cosine_pos).mpr (by linarith only [hl,cosine_sq])
    have he : binaryCurve (q/cosine) = cosine/(cosine+q) := by
      rw [binaryCurve,if_pos (by nlinarith only [hr,cosine_sq,hc])]
      have ht : 0 < cosine+q := by linarith
      field_simp
    rw [he]
    apply (div_lt_div_iff₀ (by linarith) hp).mpr
    nlinarith only [mul_pos (show 0 < cosine-q by linarith) (show 0 < q+1-2*cosine by linarith)]

/-- Above the bisector score, one polynomial decides whether the
polygon strengthens the old damping floor. -/
def crossing (q : ℝ) := q*q + (2-2*cosine)*q - 2*cosine

theorem comparison {D : ℝ} (hl : cosine < |1-D|) (hu : |1-D| < 1) :
    (envelope D < polygon |1-D| ↔ crossing |1-D| < 0) ∧
    (polygon |1-D| < envelope D ↔ 0 < crossing |1-D|) := by
  let q := |1-D|
  change cosine < q at hl
  change q < 1 at hu
  have hp : 0 < 2-q*q := by nlinarith only [hl,hu,cosine_pos]
  have hc : 0 < 2-2*cosine := by linarith only [cosine_bounds.2]
  have ht : 0 < 1-q := by linarith only [hu]
  dsimp only [envelope]
  rw [if_neg (not_le.mpr hl),polygon_high hl.le,div_lt_div_iff₀ hp hc,div_lt_div_iff₀ hc hp]
  have he : (1-q*q)*(2-2*cosine) - (1-q)*(2-q*q) = (1-q)*crossing q := by
    unfold crossing; ring
  constructor
  · rw [← sub_lt_zero,he]
    constructor
    · intro hh
      by_contra! hn
      exact hh.not_ge (mul_nonneg ht.le hn)
    · exact mul_neg_of_pos_of_neg ht
  · rw [← sub_pos,he,mul_pos_iff_of_pos_left ht]


theorem improves_high {D : ℝ} (hl : cosine < |1-D|) (hu : |1-D| ≤ 9/10) :
    envelope D < polygon |1-D| := by
  apply (comparison hl (by linarith)).1.mpr
  unfold crossing
  have ht := mul_nonneg (show 0 ≤ 9/10 - |1-D| by linarith)
    (show 0 ≤ 9/10 + |1-D| + (2 - 2*cosine) by linarith only [cosine_bounds.2,abs_nonneg (1-D)])
  linarith only [ht,cosine_tight.1]

/-- A reduction of arbitrary channels to the flagged unitary class
would give a false upper bound even for full measurement availability. -/
theorem obstruction {D : ℝ} (hl : 0 < D) (hu : D ≤ 1/20) :
    polygon (1-D) < fullOptimum D := by
  have ha : |1-D| = 1-D := abs_of_nonneg (by linarith)
  have hb : 19/20 ≤ |1-D| := by rw [ha]; linarith
  have hc : cosine < |1-D| := by linarith only [cosine_tight.2,hb]
  have ht := (comparison hc (by rw [ha];linarith)).2.mpr
  rw [← ha]
  apply lt_of_lt_of_le (ht ?_) (full_optimum_bounds hl.le (by linarith)).1
  have he := mul_nonneg (show 0 ≤ |1-D| - 19/20 by linarith)
    (show 0 ≤ |1-D| + 19/20 + (2 - 2*cosine) by linarith only [cosine_bounds.2,hb])
  unfold crossing
  linarith only [he,cosine_tight.2]

theorem half_deficit : 74/125 < fullOptimum (1/2) ∧
    fullOptimum (1/2) ≤ optimum (1/2) ∧ optimum (1/2) ≤ 5/8 := by
  refine ⟨lt_of_lt_of_le ?_ (polygon_full_lower (by norm_num) (by norm_num)),half_bounds.2⟩
  have h : 79/112 < cosine := by nlinarith only [cosine_pos,cosine_sq]
  rw [polygon_middle (by norm_num) (by linarith)]
  exact (lt_div_iff₀ (by linarith)).mpr (by linarith)

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged
