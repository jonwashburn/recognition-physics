import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.PullIsPotential

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

theorem cross_term_vanishes {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i) (φ : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (hd : ∀ i j, d i j = - d j i) (h0 : ∀ i, ∑ j, A i j * d i j = 0) :
    ∑ i, ∑ j, A i j * (φ i - φ j) * d i j = 0 := by
  have h1 : ∑ i, ∑ j, A i j * (φ i - φ j) * d i j =
      ∑ i, ∑ j, A i j * φ i * d i j - ∑ i, ∑ j, A i j * φ j * d i j := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : ∑ i, ∑ j, A i j * φ j * d i j = - ∑ i, ∑ j, A i j * φ i * d i j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i, hd j i]
    ring
  have h3 : ∑ i, ∑ j, A i j * φ i * d i j = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have := h0 i
    calc ∑ j, A i j * φ i * d i j = φ i * ∑ j, A i j * d i j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ = 0 := by rw [this, mul_zero]
  rw [h1, h2, h3]
  ring

theorem potential_turns_cost_least {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i)
    (hApos : ∀ i j, 0 ≤ A i j) (φ : Fin n → ℝ) (u : Fin n → Fin n → ℝ) (hu : ∀ i j, u i j = - u j i)
    (hsame : ∀ i, ∑ j, A i j * u i j = netOut A φ i) :
    ∑ i, ∑ j, A i j * (φ i - φ j) ^ 2 ≤ ∑ i, ∑ j, A i j * u i j ^ 2 := by
  set d : Fin n → Fin n → ℝ := fun i j => u i j - (φ i - φ j) with hd_def
  have hd : ∀ i j, d i j = - d j i := by
    intro i j; simp only [hd_def]; rw [hu i j]; ring
  have h0 : ∀ i, ∑ j, A i j * d i j = 0 := by
    intro i
    have := hsame i
    unfold netOut at this
    simp only [hd_def, mul_sub, Finset.sum_sub_distrib] at this ⊢
    linarith
  have hcross := cross_term_vanishes A hA φ d hd h0
  have expand : ∑ i, ∑ j, A i j * u i j ^ 2 =
      ∑ i, ∑ j, A i j * (φ i - φ j) ^ 2 + ∑ i, ∑ j, A i j * d i j ^ 2 +
        2 * ∑ i, ∑ j, A i j * (φ i - φ j) * d i j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hd_def]
    ring
  have hnn : 0 ≤ ∑ i, ∑ j, A i j * d i j ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hApos i j) (sq_nonneg _)))
  rw [expand, hcross]
  linarith

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
