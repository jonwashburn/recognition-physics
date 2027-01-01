import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

def netOut {n : ℕ} (A : Fin n → Fin n → ℝ) (ψ : Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, A i j * (ψ i - ψ j)

noncomputable def bondTurnCost {n : ℕ} (A : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) : ℝ := (∑ i, ∑ j, A i j * (φ i - φ j) ^ 2) / 2

theorem bonds_by_parts {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i) (φ ψ : Fin n → ℝ) :
    (∑ i, ∑ j, A i j * (φ i - φ j) * (ψ i - ψ j)) / 2 = ∑ i, φ i * netOut A ψ i := by
  have h1 : ∑ i, ∑ j, A i j * (φ i - φ j) * (ψ i - ψ j) =
      ∑ i, ∑ j, A i j * φ i * (ψ i - ψ j) - ∑ i, ∑ j, A i j * φ j * (ψ i - ψ j) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h2 : ∑ i, ∑ j, A i j * φ j * (ψ i - ψ j) = - ∑ i, ∑ j, A i j * φ i * (ψ i - ψ j) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
    ring
  have h3 : ∑ i, φ i * netOut A ψ i = ∑ i, ∑ j, A i j * φ i * (ψ i - ψ j) := by
    apply Finset.sum_congr rfl
    intro i _
    unfold netOut
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, h2, h3]
  ring

theorem bondTurnCost_add {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i) (φ ψ : Fin n → ℝ) :
    bondTurnCost A (φ + ψ) = bondTurnCost A φ + bondTurnCost A ψ + 2 * ∑ i, φ i * netOut A ψ i := by
  rw [← bonds_by_parts A hA φ ψ]
  unfold bondTurnCost
  simp only [Pi.add_apply]
  have e : ∀ i j, A i j * (φ i + ψ i - (φ j + ψ j)) ^ 2 =
      A i j * (φ i - φ j) ^ 2 + A i j * (ψ i - ψ j) ^ 2 + 2 * (A i j * (φ i - φ j) * (ψ i - ψ j)) := by
    intro i j; ring
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem pull_is_one_charge_reading_the_other {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i)
    (φ ψ : Fin n → ℝ) (b : Fin n) (q₂ : ℝ) (hψ : ∀ i, netOut A ψ i = if i = b then q₂ else 0) :
    bondTurnCost A (φ + ψ) = bondTurnCost A φ + bondTurnCost A ψ + 2 * (q₂ * φ b) := by
  have hs : ∑ i, φ i * netOut A ψ i = q₂ * φ b := by
    simp_rw [hψ, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp [mul_comm]
  rw [bondTurnCost_add A hA φ ψ, hs]

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
