import RecognitionPhysics.Derivation.Foundation.AttainedCosts
import RecognitionPhysics.Derivation.Foundation.TwoShifts

/-!
# Two comparisons characterize the admissible cost

On either of two selected rows we ask for exact preservation of midpoints
of any two attainable costs. Positivity of the output makes each such row
affine. Its intercept follows from comparison with the unit ratio. Symmetry
and one value of the combiner determine both slopes. In logarithmic
coordinates these two rows now give the centered equation at two steps.
-/

namespace RecognitionPhysics.Derivation.Foundation.AttainedCosts

open LedgerCanonicality DAlembert.LedgerFactorization
noncomputable section

def Midpoints (p : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → p ((u + v) / 2) = (p u + p v) / 2

theorem Midpoints.linear {p : ℝ → ℝ} (h : Midpoints p)
    (hn : ∀ u, 0 ≤ u → 0 ≤ p u) {x : ℝ} (hx : 0 ≤ x) :
    p x = (p 1 - p 0) * x + p 0 := by
  let g := fun x => p x - p 0
  have add (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : g (u + v) = g u + g v := by
    have hh := h (u + v) 0 (add_nonneg hu hv) le_rfl
    rw [add_zero] at hh
    unfold g
    linarith [h u v hu hv]
  have mul (n : ℕ) (u : ℝ) (hu : 0 ≤ u) : g (n * u) = n * g u := by
    induction n with
    | zero => simp [g]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add _ _ (by positivity) hu, ih]
      ring
  have pos (u : ℝ) (hu : 0 ≤ u) : 0 ≤ g u := by
    by_contra! neg
    obtain ⟨n, hlt⟩ := exists_nat_gt (p 0 / -g u)
    have ht := (div_lt_iff₀ (neg_pos.mpr neg)).mp hlt
    have hl : 0 ≤ g (n * u) + p 0 := by
      simpa [g] using hn (n * u) (by positivity)
    rw [mul n u hu] at hl
    linarith
  have mono {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : g u ≤ g v := by
    have hv := sub_nonneg.mpr huv
    have ha := add _ _ hu hv
    rw [add_sub_cancel] at ha
    linarith [pos (v - u) hv]
  have nat (n : ℕ) : g n = n * g 1 := by simpa using mul n 1 zero_le_one
  have h1 := pos 1 zero_le_one
  suffices he : g x = g 1 * x by
    unfold g at he
    linarith
  by_contra ne
  obtain ⟨n, hlt⟩ := exists_nat_gt (g 1 / |g x - g 1 * x|)
  have ht := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))).mp hlt
  let m : ℕ := ⌊n * x⌋₊
  have lo : (m:ℝ) ≤ n * x := Nat.floor_le (by positivity)
  have hi : (n:ℝ) * x < m + 1 := Nat.lt_floor_add_one _
  have hl := mono (by positivity) lo
  have hu := mono (by positivity) (show (n:ℝ) * x ≤ (↑(m+1:ℕ) : ℝ) by
    rw [Nat.cast_add_one]
    exact hi.le)
  rw [nat, mul n x hx] at hl
  rw [nat, mul n x hx, Nat.cast_add_one] at hu
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul] at ht
  rcases lt_abs.mp ht with hlt' | hlt'
  · linarith [mul_le_mul_of_nonneg_right lo h1]
  · linarith [mul_le_mul_of_nonneg_right hi.le h1]

private theorem row_reading (A : AdmissibleCost) (S : ContextualSubstitutivity A.J)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : Midpoints (S.combiner u)) :
    S.combiner u v = (S.combiner u 1 - 2 * u) * v + 2 * u := by
  have hn (w : ℝ) (hw : 0 ≤ w) : 0 ≤ S.combiner u w := by
    obtain ⟨x, hx, ex⟩ := (range_iff A u).mpr hu
    obtain ⟨y, hy, ey⟩ := (range_iff A w).mpr hw
    rw [← ex, ← ey, ← S.factors x y hx hy]
    exact add_nonneg (nonneg A (mul_pos hx hy)) (nonneg A (div_pos hx hy))
  obtain ⟨x, hx, ex⟩ := (range_iff A u).mpr hu
  have h0 := S.factors x 1 hx one_pos
  rw [mul_one, div_one, A.unit_norm, ex, ← two_mul] at h0
  rw [hr.linear hn hv, ← h0]

theorem midpoint_formula (A : AdmissibleCost) (S : ContextualSubstitutivity A.J)
    (h₁ : Midpoints (S.combiner 1)) (hd : S.combiner 1 1 = 6)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : Midpoints (S.combiner u)) :
    S.combiner v u = 2 * v + 2 * u + 2 * v * u := by
  have symm {r s : ℝ} (hr' : 0 ≤ r) (hs : 0 ≤ s) :
      S.combiner r s = S.combiner s r := by
    obtain ⟨x, hx, rfl⟩ := (range_iff A r).mpr hr'
    obtain ⟨y, hy, rfl⟩ := (range_iff A s).mpr hs
    rw [← S.factors x y hx hy, ← S.factors y x hy hx]
    exact swap A hx hy
  rw [symm hv hu, row_reading A S hu hv hr, symm hu zero_le_one,
    row_reading A S zero_le_one hu h₁, hd]
  ring

/-- The steps are logarithms of positive comparison ratios. One step
has cost one. Each midpoint law still ranges over all pairs of costs. -/
theorem two_rows_iff (A : AdmissibleCost) (S : ContextualSubstitutivity A.J)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hi : Irrational (a / b))
    (hunit : A.J (Real.exp a) = 1) :
    (∀ x : ℝ, 0 < x → A.J x = Cost.Jcost x) ↔
      Midpoints (S.combiner 1) ∧ Midpoints (S.combiner (A.J (Real.exp b))) ∧
      S.combiner 1 1 = 6 := by
  constructor
  · intro h
    obtain ⟨hra, hd⟩ := (canonical_iff A S).mp h
    have mp (r : ℝ) (hr : 0 ≤ r) : Midpoints (S.combiner r) := by
      obtain ⟨m, n, e⟩ := hra r hr
      intro u v hu hv
      rw [e u hu, e v hv, e _ (by positivity)]
      ring
    exact ⟨mp 1 zero_le_one, mp _ (nonneg A (Real.exp_pos b)), hd⟩
  rintro ⟨h₁, h₂, hd⟩
  let H : ℝ → ℝ := fun t => A.J (Real.exp t) + 1
  have h0 : H 0 = 1 := by simp only [H, Real.exp_zero, A.unit_norm, zero_add]
  have hc : Continuous H :=
    (A.continuous.comp_continuous Real.continuous_exp (fun x => Real.exp_pos x)).add continuous_const
  have hd2 : deriv (deriv H) 0 = 1 := by
    have de : deriv H = deriv (fun t => A.J (Real.exp t)) := by
      funext t
      unfold H
      rw [deriv_add_const]
    rw [de]
    exact A.calibration
  have step (s : ℝ) (hs : Midpoints (S.combiner (A.J (Real.exp s)))) :
      TwoShifts.Row H s (H s) := by
    intro t
    have ht := Real.exp_pos t
    have hp := Real.exp_pos s
    have hf := S.factors _ _ ht hp
    rw [midpoint_formula A S h₁ hd (nonneg A hp) (nonneg A ht) hs] at hf
    simp only [H, Real.exp_add, Real.exp_sub]
    linarith
  have h1 (s : ℝ) : 1 ≤ H s := le_add_of_nonneg_left (nonneg A (Real.exp_pos s))
  have law := TwoShifts.all_steps ha hb hi hc h0
    (step a (by rwa [hunit])) (step b h₂) (h1 a) (h1 b)
  intro x hx
  have h := RecognitionPhysics.Cost.FunctionalEquation.dAlembert_cosh_of_deriv2
    H h0 hc law hd2 (Real.log x)
  simp only [H, Real.exp_log hx] at h
  have hj := Cost.Jcost_exp_cosh (Real.log x)
  rw [Real.exp_log hx] at hj
  linarith

theorem unit_step (A : AdmissibleCost) : ∃ a : ℝ, 0 < a ∧ A.J (Real.exp a) = 1 := by
  obtain ⟨x, hx, he⟩ := (range_iff A 1).mpr zero_le_one
  rcases lt_trichotomy x 1 with lt | eq | gt
  · have hi : 1 < x⁻¹ := (one_lt_inv₀ hx).mpr lt
    refine ⟨Real.log x⁻¹, Real.log_pos hi, ?_⟩
    rw [Real.exp_log (inv_pos.mpr hx), ← A.reciprocal_sym x hx, he]
  · rw [eq, A.unit_norm] at he
    exact (zero_ne_one he).elim
  · exact ⟨Real.log x, Real.log_pos gt, by rwa [Real.exp_log hx]⟩

/-- Every admissible cost admits a choice of the first step. The second
may then be fixed as the first divided by the square root of two. -/
theorem fixed_steps_iff (A : AdmissibleCost) (S : ContextualSubstitutivity A.J) :
    (∀ x : ℝ, 0 < x → A.J x = Cost.Jcost x) ↔
      ∃ a : ℝ, 0 < a ∧ A.J (Real.exp a) = 1 ∧
        Midpoints (S.combiner 1) ∧
        Midpoints (S.combiner (A.J (Real.exp (a / Real.sqrt 2)))) ∧
        S.combiner 1 1 = 6 := by
  have ir (a : ℝ) (ha : 0 < a) : Irrational (a / (a / Real.sqrt 2)) := by
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ ha.ne']
    exact irrational_sqrt_two
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := unit_step A
    exact ⟨a, ha, he, (two_rows_iff A S (b := a / Real.sqrt 2) ha (by positivity) (ir a ha) he).mp h⟩
  · rintro ⟨a, ha, he, h⟩
    exact (two_rows_iff A S (b := a / Real.sqrt 2) ha (by positivity) (ir a ha) he).mpr h

end
end RecognitionPhysics.Derivation.Foundation.AttainedCosts
