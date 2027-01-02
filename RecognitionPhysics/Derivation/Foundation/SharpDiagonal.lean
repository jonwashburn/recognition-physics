import RecognitionPhysics.Derivation.Foundation.OneRow

/-!
# A sharp lower bound on the diagonal

For an admissible cost and a positive attained value u, the comparison
law may preserve midpoints on that row alone. Its diagonal value must
then be at least 4u + 2u². Equality characterizes the canonical cost.
-/

namespace RecognitionPhysics.Derivation.Foundation.AttainedCosts

open LedgerCanonicality DAlembert.LedgerFactorization Set

noncomputable section

/-- A lower bound for the slope on a fixed affine row. -/
theorem slope_bound (A : AdmissibleCost) {x d : ℝ} (hx : 1 < x)
    (h : ∀ t, A.J (x * Real.exp t) + A.J (x * Real.exp (-t)) ≤
      2 * A.J x + 2 * d * A.J (Real.exp t)) :
    A.J x * x ≤ (x - 1) * d := by
  have hp := zero_lt_one.trans hx
  have ha : 0 < A.J x := strict_above A hp (ne_of_gt hx)
  have h1 := sub_pos.mpr hx
  have slope (t : ℝ) :
      A.J x * x * (Real.cosh t - 1) ≤ (x - 1) * d * A.J (Real.exp t) := by
    let m := x * Real.cosh t
    have le : x ≤ m := by
      simpa [m] using mul_le_mul_of_nonneg_left (Real.one_le_cosh t) hp.le
    have hm := hp.trans_le le
    have hc : A.J m ≤ A.J x + d * A.J (Real.exp t) := by
      have k := A.strict_convex.convexOn.2
        (show x * Real.exp t ∈ Ioi 0 from mul_pos hp (Real.exp_pos t))
        (show x * Real.exp (-t) ∈ Ioi 0 from mul_pos hp (Real.exp_pos (-t)))
        (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
      have hm' : 1/2 * (x * Real.exp t) + 1/2 * (x * Real.exp (-t)) = m := by
        unfold m
        rw [Real.cosh_eq]
        ring
      simp only [smul_eq_mul, hm'] at k
      linarith [h t]
    have sec := A.strict_convex.convexOn.secant_mono (mem_Ioi.mpr one_pos)
      (mem_Ioi.mpr hp) (mem_Ioi.mpr hm) hx.ne' (hx.trans_le le).ne' le
    rw [A.unit_norm] at sec
    have hs := (div_le_div_iff₀ h1 (sub_pos.mpr (hx.trans_le le))).mp sec
    have hh := mul_le_mul_of_nonneg_right hc h1.le
    unfold m at hs hh
    linarith
  have hd : 0 < (x - 1) * d := by
    have p : 0 < Real.cosh 1 - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr one_ne_zero)
    exact pos_of_mul_pos_left ((mul_pos (mul_pos ha hp) p).trans_le (slope 1))
      (nonneg A (Real.exp_pos 1))
  have ht : A.J x * x / ((x - 1) * d) ≤ 1 := by
    apply curvature_bound A
    intro t
    rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm (A.J (Real.exp t))]
    exact slope t
  simpa using (div_le_iff₀ hd).mp ht

private theorem zero_grid {f : ℝ → ℝ} {a c : ℝ} (h : TwoShifts.Row f a c)
    (h0 : f 0 = 0) (h1 : f a = 0) (n : ℕ) :
    f (n * a) = 0 ∧ f ((n + 1 : ℝ) * a) = 0 := by
  induction n with
  | zero => simp [h0, h1]
  | succ n ih =>
    refine ⟨by rw [Nat.cast_succ, ih.2], ?_⟩
    have e := h ((n + 1 : ℝ) * a)
    rw [show (n + 1 : ℝ) * a - a = n * a by ring, ih.1, ih.2, mul_zero, add_zero] at e
    rw [Nat.cast_succ, add_mul ((n:ℝ) + 1), one_mul]
    exact e

/-- The same slope parameter applies at all powers of the fixed ratio. -/
theorem scaled_centers {f : ℝ → ℝ} {a q : ℝ} (hz : f 0 = 0)
    (h : ∀ t, f (t + a) + f (t - a) = 2 * f a + 2 * (1 + q * f a) * f t)
    (n : ℕ) (t : ℝ) :
    f (t + n * a) + f (t - n * a) =
      2 * f (n * a) + 2 * (1 + q * f (n * a)) * f t := by
  let E := fun s => f (t + s) + f (t - s) - (2 * f s + 2 * (1 + q * f s) * f t)
  have row : TwoShifts.Row E a (1 + q * f a) := by
    intro s
    unfold E
    rw [← add_assoc t s a, ← add_sub_assoc t s a, show t - (s + a) = t - s - a by ring,
      show t - (s - a) = t - s + a by ring]
    linear_combination h (t + s) + h (t - s) - (2 + 2 * q * f t) * h s
  have z : E 0 = 0 := by simp [E, hz]; ring
  have ha : E a = 0 := sub_eq_zero.mpr (h t)
  exact sub_eq_zero.mp (zero_grid row z ha n).1

/-- Global convexity imposes a restriction even on a single affine row. -/
theorem scaled_bound (A : AdmissibleCost) {a q : ℝ} (ha : 0 < a)
    (h : ∀ t, A.J (Real.exp (t + a)) + A.J (Real.exp (t - a)) =
      2 * A.J (Real.exp a) + 2 * (1 + q * A.J (Real.exp a)) * A.J (Real.exp t)) :
    1 ≤ q := by
  by_contra! hq
  let k := min ((1:ℝ)/2) (A.J 2 / 2)
  have h2 : 0 < A.J 2 := strict_above A (by norm_num) (by norm_num)
  have hk : 0 < k := lt_min (by norm_num) (by positivity)
  let B := 1 + (1 - q)⁻¹
  have h1 := sub_pos.mpr hq
  have hb : 0 < B := by unfold B; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log (1 + B / k) / a)
  let x := Real.exp (n * a)
  have hx : 1 + B / k < x := by
    have e := Real.exp_lt_exp.mpr ((div_lt_iff₀ ha).mp hn)
    rwa [Real.exp_log (by positivity)] at e
  have gt : 1 < x := lt_trans (lt_add_of_pos_right _ (by positivity)) hx
  have he : (1 - q)⁻¹ < A.J x := by
    have hp := zero_lt_one.trans gt
    have hl : k ≤ (A.J x + 1) / x := perUnit_lower A hp
    have b : B / k < x := by linarith
    have b' := (div_lt_iff₀ hk).mp b
    unfold B at b'
    linarith [(le_div_iff₀ hp).mp hl]
  have hc : ∀ t : ℝ, A.J (x * Real.exp t) + A.J (x * Real.exp (-t)) ≤
      2 * A.J x + 2 * (1 + q * A.J x) * A.J (Real.exp t) := by
    intro t
    have h0 : A.J (Real.exp 0) = 0 := by rw [Real.exp_zero, A.unit_norm]
    have hh := scaled_centers (f := fun t => A.J (Real.exp t)) h0 h n t
    have hs : A.J (Real.exp (t - n * a)) = A.J (Real.exp (n * a + -t)) := by
      rw [show (n:ℝ) * a + -t = -(t - n * a) by ring, Real.exp_neg,
        ← A.reciprocal_sym _ (Real.exp_pos _)]
    rw [hs, add_comm t, Real.exp_add, Real.exp_add] at hh
    exact hh.le
  have hd : 1 < (1 - q) * A.J x := by
    rw [← one_div] at he
    rw [mul_comm]
    exact (div_lt_iff₀ h1).mp he
  have hl := slope_bound A gt hc
  have hj := strict_above A (zero_lt_one.trans gt) gt.ne'
  linarith [mul_lt_mul_of_pos_right hd (sub_pos.mpr gt)]

/-- Any positive cost occurs at a ratio above one. -/
theorem positive_step (A : AdmissibleCost) {u : ℝ} (hu : 0 < u) :
    ∃ a : ℝ, 0 < a ∧ A.J (Real.exp a) = u := by
  obtain ⟨x, hx, he⟩ := (range_iff A u).mpr hu.le
  rcases lt_trichotomy x 1 with lt | eq | gt
  · have hi : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr lt
    refine ⟨Real.log x⁻¹, Real.log_pos hi, ?_⟩
    rw [Real.exp_log (inv_pos.mpr hx), ← A.reciprocal_sym x hx, he]
  · rw [eq, A.unit_norm] at he
    exact (hu.ne he).elim
  · exact ⟨Real.log x, Real.log_pos gt, by rwa [Real.exp_log hx]⟩

/-- Each affine row has a well-defined coefficient q ≥ 1. -/
theorem scaled_row (A : AdmissibleCost) (S : ContextualSubstitutivity A.J)
    {u : ℝ} (hu : 0 < u) (hr : Midpoints (S.combiner u)) :
    ∃ q : ℝ, 1 ≤ q ∧ ∀ v : ℝ, 0 ≤ v →
      S.combiner u v = 2 * u + 2 * (1 + q * u) * v := by
  obtain ⟨a,ha,he⟩ := positive_step A hu
  have hp := Real.exp_pos a
  have hn (v : ℝ) (hv : 0 ≤ v) : 0 ≤ S.combiner u v := by
    obtain ⟨y,hy,ey⟩ := (range_iff A v).mpr hv
    rw [← he, ← ey, ← S.factors _ _ hp hy]
    exact add_nonneg (nonneg A (mul_pos hp hy)) (nonneg A (div_pos hp hy))
  have h0 := S.factors _ _ hp one_pos
  rw [mul_one, div_one, A.unit_norm, he, ← two_mul] at h0
  let q := (S.combiner u 1 - 2 * u - 2) / (2 * u)
  have law (v : ℝ) (hv : 0 ≤ v) :
      S.combiner u v = 2 * u + 2 * (1 + q * u) * v := by
    rw [hr.linear hn hv, ← h0]
    unfold q
    field_simp
    ring
  refine ⟨q,?_,law⟩
  apply scaled_bound A ha
  intro t
  have ht := Real.exp_pos t
  rw [he, Real.exp_add, Real.exp_sub, swap A ht hp, S.factors _ _ hp ht, he,
    law _ (nonneg A ht)]

theorem diagonal_lower (A : AdmissibleCost) (S : ContextualSubstitutivity A.J)
    {u : ℝ} (hu : 0 < u) (hr : Midpoints (S.combiner u)) :
    4 * u + 2 * u ^ 2 ≤ S.combiner u u := by
  obtain ⟨q,hq,law⟩ := scaled_row A S hu hr
  rw [law u hu.le]
  linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg u)]

/-- At any chosen positive cost, a midpoint law and an upper bound
on the diagonal entry are equivalent to the complete cost formula. -/
theorem sharp_diagonal_iff (A : AdmissibleCost) (S : ContextualSubstitutivity A.J)
    {u : ℝ} (hu : 0 < u) :
    (∀ x : ℝ, 0 < x → A.J x = Cost.Jcost x) ↔
      Midpoints (S.combiner u) ∧ S.combiner u u ≤ 4 * u + 2 * u ^ 2 := by
  constructor
  · intro h
    obtain ⟨m,n,aff⟩ := ((canonical_iff A S).mp h).1 u hu.le
    have hr : Midpoints (S.combiner u) := by
      intro x y hx hy
      rw [aff x hx, aff y hy, aff _ (by positivity)]
      ring
    obtain ⟨hm,hd⟩ := (one_row_iff A S).mp h
    refine ⟨hr,?_⟩
    rw [midpoint_formula A S hm hd hu.le hu.le hr]
    exact le_of_eq (by ring)
  rintro ⟨hr,hd⟩
  obtain ⟨q,hq,law⟩ := scaled_row A S hu hr
  rw [law u hu.le] at hd
  have he : q = 1 := le_antisymm (by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hu)
    linarith) hq
  obtain ⟨a,ha,hv⟩ := positive_step A hu
  apply one_center A ha
  intro t
  have hp := Real.exp_pos t
  rw [Real.exp_neg, ← div_eq_mul_inv, S.factors _ _ (Real.exp_pos a) hp,
    hv, law _ (nonneg A hp), he]
  ring

end
end RecognitionPhysics.Derivation.Foundation.AttainedCosts
