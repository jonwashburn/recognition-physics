import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A two-shift criterion for the d'Alembert equation

A function that satisfies two centered recurrences need not satisfy
every such recurrence by superposition alone. When the two coefficients
are at least one, an error that vanishes at the origin cannot decay along
either arithmetic progression. Continuity then rules out an error at
the mixed shift if the two steps have irrational ratio.
-/

namespace RecognitionPhysics.Derivation.Foundation.TwoShifts

/-- A centered recurrence with step `a` and coefficient `c`. -/
def Row (f : ℝ → ℝ) (a c : ℝ) : Prop :=
  ∀ t, f (t + a) + f (t - a) = 2 * c * f t

variable {f : ℝ → ℝ} {x a b c d : ℝ}

theorem Row.reverse (h : Row f a c) : Row f (-a) c := by
  intro t
  rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm]
  exact h t

/-- Starting at zero, absolute values cannot decrease on the forward ray. -/
theorem Row.ray (h : Row f a c) (hc : 1 ≤ c) (hz : f x = 0) (n : ℕ) :
    |f (x + n * a)| ≤ |f (x + (n + 1 : ℝ) * a)| ∧
    |f (x + a)| ≤ |f (x + (n + 1 : ℝ) * a)| ∧
    (f (x + a) = 0 → f (x + (n + 1 : ℝ) * a) = 0) := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    let t := x + (n + 1 : ℝ) * a
    have e := h t
    have back : t - a = x + n * a := by unfold t; ring
    have next : x + ((n.succ : ℝ) + 1) * a = t + a := by
      unfold t
      push_cast
      ring
    rw [next, Nat.cast_succ]
    change |f t| ≤ |f (t + a)| ∧ _
    have inc : |f t| ≤ |f (t + a)| := by
      have hh := abs_add_le (f (t + a)) (f (t - a))
      rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
        abs_of_pos (lt_of_lt_of_le zero_lt_one hc), back] at hh
      have hj : |f (x + n * a)| ≤ |f t| := ih.1
      nlinarith [mul_le_mul_of_nonneg_right hc (abs_nonneg (f t))]
    refine ⟨inc, ih.2.1.trans inc, ?_⟩
    intro z
    have ht : f t = 0 := ih.2.2 z
    have hp : f (x + n * a) = 0 := by
      have k : |f (x + n * a)| ≤ |f t| := ih.1
      simpa [ht] using k
    rw [back, hp, ht, mul_zero, add_zero] at e
    exact e

theorem Row.integer (h : Row f a c) (hc : 1 ≤ c) (hz : f x = 0) (n : ℤ) :
    (n ≠ 0 → |f (x + a)| ≤ |f (x + n * a)|) ∧
    (f (x + a) = 0 → f (x + n * a) = 0) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => simp [hz]
    | succ n =>
      rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_succ (R := ℝ)]
      exact ⟨fun _ => (h.ray hc hz n).2.1, (h.ray hc hz n).2.2⟩
  | negSucc n =>
    have e : f (x + -a) = -f (x + a) := by
      rw [← sub_eq_add_neg]
      have k := h x
      rw [hz, mul_zero] at k
      exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans k)
    have r := (h.reverse.ray hc hz n).2
    rw [e, abs_neg, neg_eq_zero, mul_neg, ← neg_mul] at r
    rw [Int.cast_negSucc, Nat.cast_succ]
    exact ⟨fun _ => r.1, r.2⟩

private theorem multiple_outside (ha : 0 < a) {n : ℤ} (hp : 0 < n * a) :
    a ≤ n * a := by
  have hn : 0 < n := by exact_mod_cast pos_of_mul_pos_left hp ha.le
  have hh : (1:ℝ) ≤ n := by exact_mod_cast (show (1:ℤ) ≤ n by omega)
  simpa using mul_le_mul_of_nonneg_right hh ha.le

/-- A continuous common solution vanishing at zero and both steps vanishes everywhere. -/
theorem zero (ha : 0 < a) (hb : 0 < b) (hi : Irrational (a / b))
    (hf : Continuous f) (h : Row f a c) (k : Row f b d) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hz : f 0 = 0) (h₁ : f a = 0) (h₂ : f b = 0) :
    f = fun _ => 0 := by
  have den : Dense (AddSubgroup.closure {a,b} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hi
  have axis (n : ℤ) : f (n * a) = 0 := by
    simpa only [zero_add] using (h.integer hc hz n).2 (by rwa [zero_add])
  have first (n : ℤ) :
      (n ≠ 0 → |f (a + b)| ≤ |f (n * a + b)|) ∧
      (f (a + b) = 0 → f (n * a + b) = 0) := by
    simpa only [add_comm b] using h.integer hc h₂ n
  have mixed : f (a + b) = 0 := by
    by_contra ne
    obtain ⟨δ, hδ, he⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0))
      _ (abs_pos.mpr ne)
    obtain ⟨t, hm, ht, hlt⟩ := den.exists_between (lt_min (lt_min ha hb) hδ)
    obtain ⟨n,m,e⟩ := AddSubgroup.mem_closure_pair.mp hm
    rw [zsmul_eq_mul,zsmul_eq_mul] at e
    obtain ⟨hab,ltδ⟩ := lt_min_iff.mp hlt
    obtain ⟨lta,ltb⟩ := lt_min_iff.mp hab
    have hn : n ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul, zero_add] at e
      rw [← e] at ht ltb
      exact ltb.not_ge (multiple_outside hb ht)
    have hp : m ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, zero_mul, add_zero] at e
      rw [← e] at ht lta
      exact lta.not_ge (multiple_outside ha ht)
    have hl := (first n).1 hn |>.trans ((k.integer hd (axis n) m).1 hp)
    rw [e] at hl
    have hh := he (x := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
    rw [Real.dist_eq, hz, sub_zero] at hh
    exact hh.not_ge hl
  apply Continuous.ext_on den hf continuous_const
  intro t hm
  obtain ⟨n,m,e⟩ := AddSubgroup.mem_closure_pair.mp hm
  rw [zsmul_eq_mul,zsmul_eq_mul] at e
  rw [← e]
  exact (k.integer hd (axis n) m).2 ((first n).2 mixed)

def defect (f : ℝ → ℝ) (x s : ℝ) := f (x + s) + f (x - s) - 2 * f x * f s

theorem Row.defect_row (h : Row f a c) (x : ℝ) : Row (defect f x) a c := by
  intro t
  unfold defect
  rw [← add_assoc x t a, ← add_sub_assoc x t a, ← sub_sub,
    show x - (t - a) = x - t + a by ring]
  linear_combination h (x + t) + h (x - t) - (2 * f x) * h t

/-- With two incommensurable steps, the centered law extends to all real shifts. -/
theorem all_steps (ha : 0 < a) (hb : 0 < b) (hi : Irrational (a / b))
    (hf : Continuous f) (hz : f 0 = 1) (h : Row f a (f a)) (k : Row f b (f b))
    (hc : 1 ≤ f a) (hd : 1 ≤ f b) (x s : ℝ) :
    f (x + s) + f (x - s) = 2 * f x * f s := by
  have e : defect f x = fun _ => 0 := by
    apply zero ha hb hi _ (h.defect_row x) (k.defect_row x) hc hd
    · simp [defect, hz, two_mul]
    · unfold defect
      rw [h x]
      ring
    · unfold defect
      rw [k x]
      ring
    · unfold defect
      exact ((hf.comp (continuous_const.add continuous_id')).add
        (hf.comp (continuous_const.sub continuous_id'))).sub (continuous_const.mul hf)
  exact sub_eq_zero.mp (congrFun e s)

end RecognitionPhysics.Derivation.Foundation.TwoShifts
