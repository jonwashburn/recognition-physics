import RecognitionPhysics.Derivation.Constants.CorrectionEnvelope

/-!
# Per-entry bounds and row multiplicities

A nonnegative sequence gives a bound on the magnitude of each free entry.
The weighted series, including the number of entries, decides whether
these bounds restrict the limit at all.
-/

namespace RecognitionPhysics.Derivation.Constants.CorrectionEnvelope

open Filter AlphaConventions AlphaHigherOrder
noncomputable section

def capacity (n : ℕ) (e : ℕ → ℝ) (k : ℕ) : ℝ :=
  102 ^ (n+1+k) * e k

def flat (n : ℕ) (e : ℕ → ℝ) : Rows :=
  fun j _ => e (j - (n+1))

/-- Only later entries are bounded. Earlier rows agree entry by entry. -/
def Limited (n : ℕ) (p : Rows) (e : ℕ → ℝ) (g x : ℝ) : Prop :=
  ∃ q : Rows, (∀ j ≤ n, q j = p j) ∧
    (∀ k, ∀ i : Fin (n_fold_configs (n+1+k)), |q (n+1+k) i| ≤ e k) ∧
    Tendsto (partial_alpha AlphaHigherOrder.alpha_seed g (totals q)) atTop (nhds x)

variable {n : ℕ} {p : Rows} {e : ℕ → ℝ} {B g x a b : ℝ}

theorem tail_flat (n : ℕ) (e : ℕ → ℝ) :
    tail n (flat n e) = capacity n e := by
  funext k
  simp [tail, totals, delta_n, flat, capacity, n_fold_configs,
    face_wallpaper_pairs_eq, Finset.sum_const, nsmul_eq_mul]

theorem limited_iff :
    Limited n p e g x ↔ Reaches n p (flat n (fun k => -e k)) (flat n e) g x := by
  constructor
  · rintro ⟨q,hp,hq,hx⟩
    refine ⟨q,⟨hp,?_,?_⟩,hx⟩
    · intro k i
      simpa only [flat, Nat.add_sub_cancel_left] using (abs_le.mp (hq k i)).1
    · intro k i
      simpa only [flat, Nat.add_sub_cancel_left] using (abs_le.mp (hq k i)).2
  · rintro ⟨q,⟨hp,hl,hu⟩,hx⟩
    refine ⟨q,hp,fun k i => abs_le.mpr ?_,hx⟩
    simpa only [flat, Nat.add_sub_cancel_left] using And.intro (hl k i) (hu k i)

theorem magnitude_iff (he : ∀ k, 0 ≤ e k) (hs : HasSum (capacity n e) B) :
    Limited n p e g x ↔ |x - partialValue n p g| ≤ B := by
  have h : AfterLE n (flat n (fun k => -e k)) (flat n e) := by
    intro k i
    simpa only [flat, Nat.add_sub_cancel_left] using neg_le_self (he k)
  have hu : HasSum (tail n (flat n e)) B := by rwa [tail_flat]
  have hl : HasSum (tail n (flat n (fun k => -e k))) (-B) := by
    rw [tail_flat]
    have hneg : capacity n (fun k => -e k) = fun k => -capacity n e k := by
      funext k
      simp only [capacity, mul_neg]
    rw [hneg]
    exact hs.neg
  rw [limited_iff, attainable_iff h hl hu, Set.mem_Icc, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

/-- An intersection test which also rejects reversed target endpoints. -/
theorem window_iff (he : ∀ k, 0 ≤ e k) (hs : HasSum (capacity n e) B) :
    (∃ x ∈ Set.Icc a b, Limited n p e g x) ↔
      a ≤ b ∧ partialValue n p g - B ≤ b ∧ a ≤ partialValue n p g + B := by
  have hB : 0 ≤ B :=
    hasSum_le (fun k => mul_nonneg (by positivity) (he k)) hasSum_zero hs
  constructor
  · rintro ⟨y,⟨hy,hy₂⟩,h⟩
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((magnitude_iff he hs).mp h)
    refine ⟨hy.trans hy₂,?_,?_⟩ <;> linarith only [hy,hy₂,h₁,h₂]
  · rintro ⟨hab,hb,ha⟩
    refine ⟨max a (partialValue n p g - B), ⟨le_max_left _ _, max_le hab hb⟩,
      (magnitude_iff he hs).mpr (abs_le.mpr ⟨?_,?_⟩)⟩
    · linarith only [le_max_right a (partialValue n p g - B)]
    · have hm := max_le ha (show partialValue n p g - B ≤ partialValue n p g + B by
        linarith only [hB])
      linarith only [hm]

/-- Divergence of the nonnegative capacity suffices for every real target.
The witness can even have finite support beyond the supplied prefix. -/
theorem unbounded_completion (n : ℕ) (p : Rows) (g x : ℝ)
    (he : ∀ k, 0 ≤ e k) (hs : ¬ Summable (capacity n e)) :
    ∃ (q : Rows) (m : ℕ), (∀ j ≤ n, q j = p j) ∧
      (∀ k, ∀ i : Fin (n_fold_configs (n+1+k)), |q (n+1+k) i| ≤ e k) ∧
      (∀ k ≥ m, ∀ i : Fin (n_fold_configs (n+1+k)), q (n+1+k) i = 0) ∧
      Tendsto (partial_alpha AlphaHigherOrder.alpha_seed g (totals q)) atTop (nhds x) := by
  have hn (k : ℕ) : 0 ≤ capacity n e k := mul_nonneg (by positivity) (he k)
  obtain ⟨m,hm⟩ : ∃ m, |x - partialValue n p g| <
      ∑ i ∈ Finset.range m, capacity n e i := by
    by_contra! h
    exact hs (summable_of_sum_range_le hn h)
  let d := fun k => if k < m then e k else 0
  have hd (k : ℕ) : 0 ≤ d k := by
    dsimp [d]
    split
    · exact he k
    · exact le_rfl
  have hsum : HasSum (capacity n d) (∑ k ∈ Finset.range m, capacity n e k) := by
    have ht : HasSum (capacity n d) (∑ k ∈ Finset.range m, capacity n d k) := by
      apply hasSum_sum_of_ne_finset_zero
      intro k hk
      simp only [Finset.mem_range] at hk
      simp [capacity, d, hk]
    have eq : ∑ k ∈ Finset.range m, capacity n d k =
        ∑ k ∈ Finset.range m, capacity n e k := by
      exact Finset.sum_congr rfl fun k hk => by
        simp [capacity, d, Finset.mem_range.mp hk]
    rwa [← eq]
  obtain ⟨q,hp,hq,hx⟩ := (magnitude_iff hd hsum).mpr hm.le
  refine ⟨q,m,hp,?_,?_,hx⟩
  · intro k i
    apply (hq k i).trans
    dsimp [d]
    split
    · exact le_rfl
    · exact he k
  · intro k hk i
    have h : |q (n+1+k) i| ≤ 0 := by simpa [d, not_lt.mpr hk] using hq k i
    exact abs_nonpos_iff.mp h

theorem all_targets_iff (n : ℕ) (p : Rows) (g : ℝ) (he : ∀ k, 0 ≤ e k) :
    (∀ x, Limited n p e g x) ↔ ¬ Summable (capacity n e) := by
  constructor
  · intro h hs
    obtain ⟨B,hB⟩ := hs
    have hm := (magnitude_iff he hB).mp (h (partialValue n p g + B + 1))
    linarith only [le_trans (le_abs_self _) hm]
  · intro hs x
    obtain ⟨q,_,hp,hq,_,hx⟩ := unbounded_completion n p g x he hs
    exact ⟨q,hp,hq,hx⟩

end
end RecognitionPhysics.Derivation.Constants.CorrectionEnvelope
