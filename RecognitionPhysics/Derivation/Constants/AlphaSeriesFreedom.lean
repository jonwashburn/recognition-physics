import RecognitionPhysics.Derivation.Constants.AlphaHigherOrder

namespace RecognitionPhysics.Derivation.Constants.AlphaSeriesFreedom

open AlphaHigherOrder Filter

noncomputable section

theorem first_step (d : ℕ → ℝ) :
    partial_alpha alpha_seed (d 1) d 1 = alpha_seed := by
  simp [partial_alpha]

theorem next_step (s g : ℝ) (d : ℕ → ℝ) (n : ℕ) :
    partial_alpha s g d (n + 1) = partial_alpha s g d n + d (n + 1) := by
  simp only [partial_alpha, Finset.sum_range_succ, add_assoc]

def completion (s g : ℝ) (d : ℕ → ℝ) (n : ℕ) (target : ℝ) (j : ℕ) : ℝ :=
  if j ≤ n then d j else if j = n + 1 then target - partial_alpha s g d n else 0

theorem prefix_preserved (s g : ℝ) (d : ℕ → ℝ) (n : ℕ) (target : ℝ) {j : ℕ} (hj : j ≤ n) :
    partial_alpha s g (completion s g d n target) j = partial_alpha s g d j := by
  unfold partial_alpha
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk1 : k + 1 ≤ n := le_trans (Finset.mem_range.mp hk) hj
  exact if_pos hk1

theorem completion_value (s g : ℝ) (d : ℕ → ℝ) (n : ℕ) (target : ℝ) {j : ℕ}
    (hj : n + 1 ≤ j) :
    partial_alpha s g (completion s g d n target) j = target := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [next_step, prefix_preserved s g d n target le_rfl]
    simp [completion]
  | succ k hk ih =>
    rw [next_step, ih]
    have h1 : ¬ k + 1 ≤ n := by omega
    have h2 : k ≠ n := by omega
    simp [completion, h1, h2]

theorem any_limit_after_prefix (d : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) (target : ℝ) :
    ∃ e : ℕ → ℝ, (∀ j ≤ n, e j = d j) ∧
      (∀ j ≤ n, partial_alpha alpha_seed (e 1) e j = partial_alpha alpha_seed (d 1) d j) ∧
      (∀ j > n + 1, e j = 0) ∧
      Tendsto (fun j => partial_alpha alpha_seed (e 1) e j) atTop (nhds target) := by
  let e := completion alpha_seed (d 1) d n target
  have he (j : ℕ) (hj : j ≤ n) : e j = d j := if_pos hj
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro j hj
    rw [he 1 hn]
    exact prefix_preserved _ _ _ _ _ hj
  · intro j hj
    have h1 : ¬ j ≤ n := by omega
    have h2 : j ≠ n + 1 := by omega
    simp [e, completion, h1, h2]
  · rw [he 1 hn]
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨n + 1, fun j hj => ?_⟩
    rw [show partial_alpha alpha_seed (d 1) e j = target from completion_value _ _ _ _ _ hj,
      dist_self]
    exact hε

theorem precision_hypothesis_inhabited : Nonempty AlphaPrecisionHypothesis := by
  obtain ⟨e, he, _, _, ht⟩ :=
    any_limit_after_prefix (fun _ => delta_1) (n := 1) le_rfl CODATA_alpha_inv
  exact ⟨⟨e, he 1 le_rfl, ht⟩⟩

theorem distinct_limit_with_same_prefix (a : AlphaPrecisionHypothesis) {n : ℕ} (hn : 1 ≤ n)
    (z : ℝ) (hz : z ≠ CODATA_alpha_inv) :
    ∃ e : ℕ → ℝ, e 1 = delta_1 ∧ (∀ j ≤ n, e j = a.deltas j) ∧
      Tendsto (fun j => partial_alpha alpha_seed (e 1) e j) atTop (nhds z) ∧
      ¬ Tendsto (fun j => partial_alpha alpha_seed (e 1) e j) atTop (nhds CODATA_alpha_inv) := by
  obtain ⟨e, he, _, _, ht⟩ := any_limit_after_prefix a.deltas hn z
  exact ⟨e, (he 1 hn).trans a.delta_1_matches, he, ht, fun hc => hz (tendsto_nhds_unique ht hc)⟩

end

end RecognitionPhysics.Derivation.Constants.AlphaSeriesFreedom
