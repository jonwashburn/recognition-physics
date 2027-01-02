import RecognitionPhysics.Derivation.Economics.ResourceLedger

/-!
# Moving toward or away from a requirement

The difference of two comparison costs factors. The order of the
capacities and a product test give its sign even when a transition crosses
the requirement. On one side of the requirement the sign is independent
of the positive offset.
-/

namespace RecognitionPhysics.Derivation.Economics.CapacityComparison

open RecognitionPhysics.Ethics.Cost
open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open StockCalibration ConsumptionCapacity ResourceLedger

variable {x y b : ℝ} {m n d : ℕ}

theorem factor (hx : 0 < x) (hy : 0 < y) :
    Jcost y - Jcost x = (y - x) * (x * y - 1) / (2 * x * y) := by
  unfold Jcost
  field_simp
  ring

theorem test (hb : 0 < b) :
    0 < Jcost (ratio b d n) - Jcost (ratio b d m) ↔
      0 < ((n : ℝ) - m) * ((b + m) * (b + n) - (b + d)^2) := by
  have hd : 0 < b + d := by positivity
  have hm : 0 < ratio b d m := by unfold ratio; positivity
  have hn : 0 < ratio b d n := by unfold ratio; positivity
  rw [factor hm hn, div_pos_iff_of_pos_right (by positivity)]
  have eq :
      (ratio b d n - ratio b d m) * (ratio b d m * ratio b d n - 1) =
      (((n : ℝ) - m) * ((b + m) * (b + n) - (b + d)^2)) / (b + d)^3 := by
    unfold ratio
    field_simp
    ring
  rw [eq, div_pos_iff_of_pos_right (by positivity)]

theorem below (hb : 0 < b) (hm : m ≤ d) (h : n < m) :
    0 < Jcost (ratio b d n) - Jcost (ratio b d m) := by
  apply (test hb).mpr
  have hnm : (n : ℝ) < m := by exact_mod_cast h
  have hmd : (m : ℝ) ≤ d := by exact_mod_cast hm
  have hnd := hnm.trans_le hmd
  apply mul_pos_of_neg_of_neg (sub_neg.mpr hnm)
  rw [sub_neg,sq]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (by linarith) (by linarith) (by positivity) (by positivity)

theorem above (hb : 0 < b) (hm : d ≤ m) (h : m < n) :
    0 < Jcost (ratio b d n) - Jcost (ratio b d m) := by
  apply (test hb).mpr
  have hmn : (m : ℝ) < n := by exact_mod_cast h
  have hdm : (d : ℝ) ≤ m := by exact_mod_cast hm
  have hdn := hdm.trans_lt hmn
  apply mul_pos (sub_pos.mpr hmn)
  rw [sub_pos,sq]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (by linarith) (by linarith) (by positivity) (by positivity)

variable (c : Scale) (a : Action) {s t : PhysicalState} {i : Person}

theorem harm_iff :
    0 < changeAt c a s t i ↔ 0 < ((amount t i : ℝ) - amount s i) *
      ((c.offset i + amount s i) * (c.offset i + amount t i) -
        (c.offset i + c.need i)^2) := by
  rw [change_eq]
  exact test (c.pos i)

theorem harm_of_loss (hs : amount s i ≤ c.need i) (ht : amount t i < amount s i) :
    0 < changeAt c a s t i := by
  rw [change_eq]
  exact below (c.pos i) hs ht

theorem relief_of_gain (hs : amount s i < amount t i) (ht : amount t i ≤ c.need i) :
    changeAt c a s t i < 0 := by
  rw [change_eq, sub_neg]
  exact sub_pos.mp (below (c.pos i) ht hs)

theorem gap_matters :
    Jcost (ratio 1 2 5) - Jcost (ratio 1 2 0) < 0 ∧
      0 < Jcost (ratio 5 2 5) - Jcost (ratio 5 2 0) := by
  norm_num [Jcost,ratio]

end RecognitionPhysics.Derivation.Economics.CapacityComparison
