import RecognitionPhysics.Derivation.Constants.AlphaSeriesFreedom

namespace RecognitionPhysics.Derivation.Constants.FiniteCorrectionFreedom

open AlphaHigherOrder AlphaSeriesFreedom Filter

noncomputable section

def uniform (n : ℕ) (x : ℝ) : VoxelSeamCorrection n :=
  fun _ => x / (n_fold_configs n : ℝ)

theorem count_positive (n : ℕ) : 0 < n_fold_configs n := by
  rw [n_fold_configs, face_wallpaper_pairs_eq]
  positivity

theorem sum_uniform (n : ℕ) (x : ℝ) : delta_n n (uniform n x) = x := by
  have hp : (n_fold_configs n : ℝ) ≠ 0 := by exact_mod_cast (count_positive n).ne.symm
  simp only [delta_n, uniform, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ hp

theorem dilute (n : ℕ) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, n ≤ m ∧ |x / (n_fold_configs (m + 1) : ℝ)| < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|x| / ε)
  let m := n + k
  have hk1 : k < n_fold_configs (m + 1) := by
    rw [n_fold_configs, face_wallpaper_pairs_eq]
    have h : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (m + 1) ≤ 102 ^ (m + 1) := Nat.pow_le_pow_left (by decide) _
    omega
  have hp : 0 < (n_fold_configs (m + 1) : ℝ) := by exact_mod_cast count_positive (m + 1)
  refine ⟨m, by omega, ?_⟩
  rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp, mul_comm]
  exact (div_lt_iff₀ hε).mp (hk.trans (by exact_mod_cast hk1))

theorem tiny_symmetric_completion (p : ∀ j, VoxelSeamCorrection j)
    {n : ℕ} (hn : 1 ≤ n) (target : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : ∀ j, VoxelSeamCorrection j) (m : ℕ), n < m ∧
      (∀ j ≤ n, q j = p j) ∧
      (∀ j > n, ∀ i k : Fin (n_fold_configs j), q j i = q j k ∧ |q j i| < ε) ∧
      (∀ j > n, j ≠ m → ∀ i : Fin (n_fold_configs j), q j i = 0) ∧
      (∀ j ≥ m, partial_alpha AlphaHigherOrder.alpha_seed (delta_n 1 (q 1))
        (fun k => delta_n k (q k)) j = target) := by
  let d (j : ℕ) := if j ≤ n then delta_n j (p j) else 0
  let s := AlphaHigherOrder.alpha_seed
  let g := d 1
  let x := target - partial_alpha s g d n
  obtain ⟨m, hm, hx⟩ := dilute n x hε
  have he : partial_alpha s g d m = partial_alpha s g d n := by
    clear hx
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [next_step, ih]
      simp [d, show ¬ k + 1 ≤ n by omega]
  let q (j : ℕ) : VoxelSeamCorrection j :=
    if j ≤ n then p j else if j = m + 1 then uniform j x else fun _ => 0
  have hd : (fun j => delta_n j (q j)) = completion s g d m target := by
    funext j
    by_cases hj : j ≤ n
    · simp [q, completion, d, hj, hj.trans hm]
    by_cases hjm : j = m + 1
    · subst j
      simp [q, hj, sum_uniform, completion, he, x]
    · by_cases hk : j ≤ m
      · simp [q, completion, d, hj, hjm, hk, delta_n]
      · simp [q, completion, hj, hjm, hk, delta_n]
  have hg : delta_n 1 (q 1) = g := by simp [g, q, d, hn]
  refine ⟨q, m + 1, by omega, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact if_pos hj
  · intro j hj i k
    by_cases hjm : j = m + 1
    · subst j
      simp [q, hj.not_ge, uniform, hx]
    · simp [q, hj.not_ge, hjm, hε]
  · intro j hj hjm i
    simp [q, hj.not_ge, hjm]
  · intro j hj
    rw [hd, hg]
    exact completion_value _ _ _ _ _ hj

end

end RecognitionPhysics.Derivation.Constants.FiniteCorrectionFreedom
