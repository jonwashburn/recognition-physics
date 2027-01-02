import RecognitionPhysics.Derivation.Constants.AlphaCoefficientBudget

/-!
# Exact limits after a fixed coefficient prefix

The lower and upper bounds are supplied separately for each entry.
Only the sums of the rows after the cutoff need be summable.
-/

namespace RecognitionPhysics.Derivation.Constants.CorrectionEnvelope

open Filter AlphaConventions AlphaHigherOrder
open AlphaSeriesFreedom (next_step)
noncomputable section

abbrev Rows := ∀ j, VoxelSeamCorrection j

/-- The first free row has order n+1. -/
def tail (n : ℕ) (p : Rows) (k : ℕ) : ℝ := totals p (n + 1 + k)

def partialValue (n : ℕ) (p : Rows) (g : ℝ) : ℝ :=
  partial_alpha AlphaHigherOrder.alpha_seed g (totals p) n

def AfterLE (n : ℕ) (l u : Rows) : Prop :=
  ∀ k, ∀ i : Fin (n_fold_configs (n + 1 + k)), l (n+1+k) i ≤ u (n+1+k) i

def Within (n : ℕ) (p l u q : Rows) : Prop :=
  (∀ j ≤ n, q j = p j) ∧ AfterLE n l q ∧ AfterLE n q u

/-- The subtraction g is fixed throughout the completion. -/
def Reaches (n : ℕ) (p l u : Rows) (g x : ℝ) : Prop :=
  ∃ q, Within n p l u q ∧
    Tendsto (partial_alpha AlphaHigherOrder.alpha_seed g (totals q)) atTop (nhds x)

variable {n : ℕ} {p q l u : Rows} {a b g x : ℝ}

theorem tail_le (h : AfterLE n l u) : tail n l ≤ tail n u :=
  fun k => Finset.sum_le_sum (s := Finset.univ) fun i _ => h k i

theorem tail_summable (hq : Within n p l u q)
    (hl : Summable (tail n l)) (hu : Summable (tail n u)) :
    Summable (tail n q) := by
  have h : Summable (fun k => tail n q k - tail n l k) :=
    Summable.of_nonneg_of_le (fun k => sub_nonneg.mpr (tail_le hq.2.1 k))
      (fun k => sub_le_sub (tail_le hq.2.2 k) (le_refl _)) (hu.sub hl)
  simpa only [sub_add_cancel] using h.add hl

/-- Preserve each old coefficient, including the ones whose sum cancels. -/
theorem prefix_eq (hp : ∀ j ≤ n, q j = p j) :
    partialValue n q g = partialValue n p g := by
  unfold partialValue partial_alpha
  congr 1
  exact Finset.sum_congr rfl fun k hk => by
    have h : k + 1 ≤ n := Finset.mem_range.mp hk
    simp only [totals, hp _ h]

theorem split (n : ℕ) (q : Rows) (g : ℝ) (m : ℕ) :
    partial_alpha AlphaHigherOrder.alpha_seed g (totals q) (m + n) =
      partialValue n q g + ∑ k ∈ Finset.range m, tail n q k := by
  induction m with
  | zero => simp [partialValue]
  | succ m ih =>
    rw [Nat.succ_add, next_step, ih, Finset.sum_range_succ, ← add_assoc]
    rw [tail, show n + 1 + m = m + n + 1 by omega]

theorem limit (hp : ∀ j ≤ n, q j = p j) (hs : HasSum (tail n q) a) :
    Tendsto (partial_alpha AlphaHigherOrder.alpha_seed g (totals q)) atTop (nhds (partialValue n p g + a)) := by
  rw [← tendsto_add_atTop_iff_nat n]
  simp only [split, prefix_eq hp]
  exact tendsto_const_nhds.add hs.tendsto_sum_nat

/-- At a given endpoint every free coefficient is forced, even if some
bounds are zero or vary from entry to entry. -/
theorem equal_if_same_sum (h : AfterLE n l u)
    (hl : HasSum (tail n l) a) (hu : HasSum (tail n u) a) :
    ∀ j > n, l j = u j := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ j from hj)
  funext i
  by_contra hn
  have hs : tail n l k < tail n u k :=
    Finset.sum_lt_sum (fun t _ => h k t)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h k i) hn⟩
  exact (lt_irrefl a) (hasSum_lt (tail_le h) hs hl hu)

/-- One common interpolation fraction works throughout the free tail. -/
def interpolate (n : ℕ) (p l u : Rows) (t : ℝ) : Rows :=
  fun j i => if j ≤ n then p j i else (1-t) * l j i + t * u j i

theorem interpolate_within (p : Rows) (h : AfterLE n l u) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : Within n p l u (interpolate n p l u t) := by
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · funext i
    exact if_pos hj
  · intro k i
    rw [interpolate, if_neg (by omega : ¬ n + 1 + k ≤ n)]
    linarith only [mul_nonneg ht.1 (sub_nonneg.mpr (h k i))]
  · intro k i
    rw [interpolate, if_neg (by omega : ¬ n + 1 + k ≤ n)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (h k i))]

theorem interpolate_sum (n : ℕ) (p : Rows) (t : ℝ)
    (hl : HasSum (tail n l) a) (hu : HasSum (tail n u) b) :
    HasSum (tail n (interpolate n p l u t)) ((1-t)*a + t*b) := by
  have e : tail n (interpolate n p l u t) =
      fun k => (1-t)*tail n l k + t*tail n u k := by
    funext k
    simp only [tail, totals, delta_n, interpolate, if_neg (by omega : ¬ n + 1 + k ≤ n),
      Finset.sum_add_distrib, Finset.mul_sum]
  rw [e]
  exact (hl.mul_left _).add (hu.mul_left _)

theorem attainable_iff (h : AfterLE n l u)
    (hl : HasSum (tail n l) a) (hu : HasSum (tail n u) b) :
    Reaches n p l u g x ↔ x ∈ Set.Icc (partialValue n p g + a) (partialValue n p g + b) := by
  constructor
  · rintro ⟨q,hq,hx⟩
    have hs := (tail_summable hq hl.summable hu.summable).hasSum
    rw [tendsto_nhds_unique hx (limit hq.1 hs)]
    exact ⟨add_le_add_right (hasSum_le (tail_le hq.2.1) hl hs) _,
      add_le_add_right (hasSum_le (tail_le hq.2.2) hs hu) _⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨t,ht,e⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1, x = partialValue n p g + ((1-t)*a+t*b) := by
      rcases (hasSum_le (tail_le h) hl hu).eq_or_lt with hab | hab
      · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
      · have hd : 0 < b-a := sub_pos.mpr hab
        refine ⟨(x - (partialValue n p g + a)) / (b-a),
          ⟨div_nonneg (sub_nonneg.mpr ha) hd.le, (div_le_one hd).mpr (by linarith)⟩, ?_⟩
        field_simp
        ring
    have hq := interpolate_within p h ht
    exact ⟨_,hq,e.symm ▸ limit hq.1 (interpolate_sum n p t hl hu)⟩

end
end RecognitionPhysics.Derivation.Constants.CorrectionEnvelope
