import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

open Finset

noncomputable def credW (p : ℝ) (b : Fin 2) : ℝ := if b = 1 then p else 1 - p

noncomputable def dev (p : ℝ) (b : Fin 2) : ℝ := (if b = 1 then 1 else 0) - p

noncomputable def histCount (p : ℝ) {N : ℕ} (x : Fin N → Fin 2) : ℝ := ∏ l, credW p (x l)

def creditsAt {N : ℕ} (x : Fin N → Fin 2) : ℕ := (univ.filter (fun l => x l = 1)).card

theorem creditsAt_sub (p : ℝ) {N : ℕ} (x : Fin N → Fin 2) :
    (creditsAt x : ℝ) - N * p = ∑ l, dev p (x l) := by
  simp only [creditsAt, dev, Finset.sum_sub_distrib, Finset.card_filter]
  push_cast
  simp

theorem nfold_count (a : Fin 2 → ℂ) (h : Complex.normSq (a 0) + Complex.normSq (a 1) = 1) {N : ℕ}
    (x : Fin N → Fin 2) : Complex.normSq (∏ l, a (x l)) = histCount (Complex.normSq (a 1)) x := by
  have hb : ∀ b : Fin 2, Complex.normSq (a b) = credW (Complex.normSq (a 1)) b := by
    intro b
    fin_cases b
    · simp [credW]; linarith
    · simp [credW]
  rw [map_prod, histCount]
  exact Finset.prod_congr rfl (fun l _ => hb (x l))

theorem pair_moment (p : ℝ) {N : ℕ} (i j : Fin N) :
    ∑ x : Fin N → Fin 2, histCount p x * (dev p (x i) * dev p (x j)) = if i = j then p * (1 - p) else 0 := by
  classical
  let F : Fin N → Fin 2 → ℝ := fun l b =>
    credW p b * ((if l = i then dev p b else 1) * (if l = j then dev p b else 1))
  have hfac : ∀ x : Fin N → Fin 2, histCount p x * (dev p (x i) * dev p (x j)) = ∏ l, F l (x l) := by
    intro x
    simp only [F]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp [histCount]
  have hF : ∀ l, ∑ b, F l b =
      if l = i then (if l = j then p * (1 - p) else 0) else (if l = j then 0 else 1) := by
    intro l
    by_cases hi : l = i <;> by_cases hj : l = j <;> simp [F, hi, hj, credW, dev, Fin.sum_univ_two] <;> ring
  rw [Finset.sum_congr rfl (fun x _ => hfac x), ← Fintype.prod_sum F]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hF' : ∀ l, ∑ b, F l b = if l = i then p * (1 - p) else 1 := by
      intro l
      rw [hF l]
      by_cases hl : l = i <;> simp [hl]
    rw [Finset.prod_congr rfl (fun l _ => hF' l), Finset.prod_ite_eq']
    simp
  · rw [if_neg hij]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hF i, if_pos rfl, if_neg hij]

theorem frequency_spread (p : ℝ) (N : ℕ) :
    ∑ x : Fin N → Fin 2, histCount p x * ((creditsAt x : ℝ) - N * p) ^ 2 = N * (p * (1 - p)) := by
  classical
  have h1 : ∀ x : Fin N → Fin 2, histCount p x * ((creditsAt x : ℝ) - N * p) ^ 2 =
      ∑ i, ∑ j, histCount p x * (dev p (x i) * dev p (x j)) := by
    intro x
    rw [creditsAt_sub, sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
  rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_comm])]
  simp only [pair_moment]
  simp

theorem frequency_concentrates (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) :
    ∑ x ∈ univ.filter (fun x : Fin N → Fin 2 => ε * N ≤ |(creditsAt x : ℝ) - N * p|), histCount p x ≤
      p * (1 - p) / (N * ε ^ 2) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : ∀ x : Fin N → Fin 2, 0 ≤ histCount p x := by
    intro x
    apply Finset.prod_nonneg
    intro l _
    unfold credW
    split_ifs <;> linarith
  have hpos : 0 < (ε * N) ^ 2 := by positivity
  calc ∑ x ∈ univ.filter (fun x : Fin N → Fin 2 => ε * N ≤ |(creditsAt x : ℝ) - N * p|), histCount p x
      ≤ ∑ x ∈ univ.filter (fun x : Fin N → Fin 2 => ε * N ≤ |(creditsAt x : ℝ) - N * p|),
          histCount p x * (((creditsAt x : ℝ) - N * p) ^ 2 / (ε * N) ^ 2) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [Finset.mem_filter] at hx
        have hsq : (ε * N) ^ 2 ≤ ((creditsAt x : ℝ) - N * p) ^ 2 := by
          rw [← sq_abs ((creditsAt x : ℝ) - N * p)]
          exact pow_le_pow_left₀ (by positivity) hx.2 2
        have h1 : 1 ≤ ((creditsAt x : ℝ) - N * p) ^ 2 / (ε * N) ^ 2 := (one_le_div hpos).mpr hsq
        nlinarith [hc x]
    _ ≤ ∑ x : Fin N → Fin 2, histCount p x * (((creditsAt x : ℝ) - N * p) ^ 2 / (ε * N) ^ 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro x _ _
        exact mul_nonneg (hc x) (div_nonneg (sq_nonneg _) hpos.le)
    _ = (∑ x : Fin N → Fin 2, histCount p x * ((creditsAt x : ℝ) - N * p) ^ 2) / (ε * N) ^ 2 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun x _ => by ring)
    _ = p * (1 - p) / (N * ε ^ 2) := by
        rw [frequency_spread]
        field_simp

theorem sum_histCount (p : ℝ) (N : ℕ) : ∑ x : Fin N → Fin 2, histCount p x = 1 := by
  unfold histCount
  rw [← Fintype.prod_sum (fun _ b => credW p b)]
  simp [credW, Fin.sum_univ_two]

theorem balances_unbounded_for_independent_repetitions (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (M : ℝ) :
    ∃ (N : ℕ) (x : Fin N → Fin 2), M < |(creditsAt x : ℝ) - N * p| := by
  by_contra h
  push_neg at h
  have hq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (M ^ 2 / (p * (1 - p)))
  have hspread := frequency_spread p N
  have hle : ∑ x : Fin N → Fin 2, histCount p x * ((creditsAt x : ℝ) - N * p) ^ 2 ≤
      ∑ x : Fin N → Fin 2, histCount p x * M ^ 2 := by
    refine Finset.sum_le_sum (fun x _ => ?_)
    have hw : 0 ≤ histCount p x := by
      unfold histCount
      exact Finset.prod_nonneg (fun l _ => by unfold credW; split_ifs <;> linarith)
    have hd := h N x
    have hM : 0 ≤ M := (abs_nonneg _).trans hd
    have h2 : ((creditsAt x : ℝ) - N * p) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hd 2
    exact mul_le_mul_of_nonneg_left h2 hw
  rw [hspread, ← Finset.sum_mul, sum_histCount, one_mul] at hle
  rw [div_lt_iff₀ hq] at hN
  linarith

end RecognitionPhysics.Derivation.Quantum.OpenPosting
