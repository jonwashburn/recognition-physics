import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.TurnPotentialSign

/-!
# Comparison away from a distinguished vertex

The two inequalities use nonnegative edge weights and strictly
positive grounding. The boundary comparison is given at one vertex.
-/

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

noncomputable section

theorem screened_potential_falls {n : ℕ} (A : Fin n → Fin n → ℝ) (μ D M : ℝ) (φ : Fin n → ℝ) (a : Fin n)
    (hA : ∀ i j, 0 ≤ A i j) (hD : ∀ i, ∑ j, A i j ≤ D) (hμ : 0 < μ) (hM0 : 0 ≤ M) (hM : ∀ i, φ i ≤ M)
    (dist : Fin n → ℕ) (hda : dist a = 0) (hbond : ∀ i j, 0 < A i j → dist i ≤ dist j + 1)
    (hlaw : ∀ i, i ≠ a → groundedOut A (fun _ => μ) φ i = 0) :
    ∀ k : ℕ, ∀ i, k ≤ dist i → φ i ≤ (D / (D + μ)) ^ k * M := by
  have hD0 : 0 ≤ D := le_trans (Finset.sum_nonneg (fun j _ => hA a j)) (hD a)
  have hDμ : 0 < D + μ := by linarith
  intro k
  induction k with
  | zero =>
    intro i _
    simpa using hM i
  | succ k ih =>
    intro i hi
    have hia : i ≠ a := by
      intro h
      rw [h, hda] at hi
      omega
    have hl : ∑ j, A i j * (φ i - φ j) + μ * φ i = 0 := hlaw i hia
    have hB0 : 0 ≤ (D / (D + μ)) ^ k * M := mul_nonneg (pow_nonneg (div_nonneg hD0 hDμ.le) k) hM0
    have hterm : ∀ j, A i j * φ j ≤ A i j * ((D / (D + μ)) ^ k * M) := by
      intro j
      rcases (hA i j).lt_or_eq with hpos | hzero
      · have hdj : k ≤ dist j := by
          have := hbond i j hpos
          omega
        exact mul_le_mul_of_nonneg_left (ih j hdj) (hA i j)
      · rw [← hzero]
        simp
    have hsum : ∑ j, A i j * φ j ≤ (∑ j, A i j) * ((D / (D + μ)) ^ k * M) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => hterm j)
    have hexpand : ∑ j, A i j * (φ i - φ j) = (∑ j, A i j) * φ i - ∑ j, A i j * φ j := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hd0 : 0 ≤ ∑ j, A i j := Finset.sum_nonneg (fun j _ => hA i j)
    have hdμ : 0 < ∑ j, A i j + μ := by linarith
    have h1 : (∑ j, A i j + μ) * φ i ≤ (∑ j, A i j) * ((D / (D + μ)) ^ k * M) := by
      rw [hexpand] at hl
      nlinarith [hl, hsum]
    have h2 : φ i ≤ (∑ j, A i j) * ((D / (D + μ)) ^ k * M) / (∑ j, A i j + μ) := by
      rw [le_div_iff₀ hdμ]
      linarith
    have h3 : (∑ j, A i j) * ((D / (D + μ)) ^ k * M) / (∑ j, A i j + μ)
        ≤ D * ((D / (D + μ)) ^ k * M) / (D + μ) := by
      rw [div_le_div_iff₀ hdμ hDμ]
      have hx := mul_nonneg (mul_nonneg (sub_nonneg.mpr (hD i)) hB0) hμ.le
      nlinarith [hx]
    calc φ i ≤ D * ((D / (D + μ)) ^ k * M) / (D + μ) := le_trans h2 h3
      _ = (D / (D + μ)) ^ (k + 1) * M := by
        rw [pow_succ]
        field_simp

theorem screened_comparison {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (hg : ∀ i, 0 < g i)
    (hA : ∀ i j, 0 ≤ A i j) (φ ψ : Fin n → ℝ) (a : Fin n)
    (hφ : ∀ i, i ≠ a → groundedOut A g φ i ≤ 0)
    (hψ : ∀ i, i ≠ a → 0 ≤ groundedOut A g ψ i)
    (ha : φ a ≤ ψ a) : ∀ i, φ i ≤ ψ i := by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => φ i - ψ i) ⟨a, Finset.mem_univ a⟩
  intro i
  have hki : φ i - ψ i ≤ φ k - ψ k := hk i (Finset.mem_univ i)
  by_contra hlt
  push_neg at hlt
  have hpos : 0 < φ k - ψ k := by linarith
  have hka : k ≠ a := by
    intro h
    rw [h] at hpos
    linarith
  have h1 : ∑ j, A k j * (φ k - φ j) + g k * φ k ≤ 0 := hφ k hka
  have h2 : 0 ≤ ∑ j, A k j * (ψ k - ψ j) + g k * ψ k := hψ k hka
  have hsum : 0 ≤ ∑ j, A k j * ((φ k - φ j) - (ψ k - ψ j)) := by
    apply Finset.sum_nonneg
    intro j _
    have hj : φ j - ψ j ≤ φ k - ψ k := hk j (Finset.mem_univ j)
    apply mul_nonneg (hA k j)
    linarith
  have hexp : ∑ j, A k j * ((φ k - φ j) - (ψ k - ψ j)) = ∑ j, A k j * (φ k - φ j) - ∑ j, A k j * (ψ k - ψ j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hm : 0 < g k * (φ k - ψ k) := mul_pos (hg k) hpos
  nlinarith [hsum, hexp, h1, h2, hm]

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
