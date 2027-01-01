import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.TurnPotentialSign

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

noncomputable section

def screenedCost {n : ℕ} (A : Fin n → Fin n → ℝ) (g s φ : Fin n → ℝ) : ℝ :=
  bondTurnCost A φ / 2 + ∑ i, g i * φ i ^ 2 / 2 - ∑ i, s i * φ i

theorem bondTurnCost_smul {n : ℕ} (A : Fin n → Fin n → ℝ) (c : ℝ) (v : Fin n → ℝ) :
    bondTurnCost A (c • v) = c ^ 2 * bondTurnCost A v := by
  unfold bondTurnCost
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_div_assoc']
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem screenedCost_expand {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i) (g s φ v : Fin n → ℝ) (ε : ℝ) :
    screenedCost A g s (φ + ε • v) = screenedCost A g s φ + ε * ∑ i, v i * (groundedOut A g φ i - s i) +
      ε ^ 2 * (bondTurnCost A v / 2 + ∑ i, g i * v i ^ 2 / 2) := by
  have hj := bondTurnCost_add A hA (ε • v) φ
  rw [bondTurnCost_smul] at hj
  have hcomm : φ + ε • v = ε • v + φ := add_comm _ _
  have h1 : ∑ i, g i * (ε • v + φ) i ^ 2 / 2 =
      ∑ i, g i * φ i ^ 2 / 2 + ε * ∑ i, g i * φ i * v i + ε ^ 2 * ∑ i, g i * v i ^ 2 / 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∑ i, s i * (ε • v + φ) i = ∑ i, s i * φ i + ε * ∑ i, s i * v i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h3 : ∑ i, (ε • v) i * netOut A φ i = ε * ∑ i, v i * netOut A φ i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h4 : ∑ i, v i * (groundedOut A g φ i - s i) =
      ∑ i, v i * netOut A φ i + ∑ i, g i * φ i * v i - ∑ i, s i * v i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold groundedOut
    ring
  unfold screenedCost
  rw [hcomm, hj, h1, h2, h3, h4]
  ring

theorem stationary_iff_screened {n : ℕ} (A : Fin n → Fin n → ℝ) (g s φ : Fin n → ℝ) :
    (∀ v : Fin n → ℝ, ∑ i, v i * (groundedOut A g φ i - s i) = 0) ↔ ∀ i, groundedOut A g φ i = s i := by
  constructor
  · intro h i
    have hi := h (Pi.single i 1)
    simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hi
    linarith
  · intro h v
    apply Finset.sum_eq_zero
    intro i _
    rw [h i, sub_self, mul_zero]

theorem screened_is_least_cost {n : ℕ} (A : Fin n → Fin n → ℝ) (hA : ∀ i j, A i j = A j i) (hA0 : ∀ i j, 0 ≤ A i j)
    (g s φ : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (h : ∀ i, groundedOut A g φ i = s i) (ψ : Fin n → ℝ) :
    screenedCost A g s φ ≤ screenedCost A g s ψ := by
  have hψ : ψ = φ + (1 : ℝ) • (ψ - φ) := by
    funext i
    simp
  have hL : ∑ i, (ψ - φ) i * (groundedOut A g φ i - s i) = 0 :=
    (stationary_iff_screened A g s φ).mpr h (ψ - φ)
  have hT : 0 ≤ bondTurnCost A (ψ - φ) := by
    unfold bondTurnCost
    apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hA0 i j) (sq_nonneg _)
  have hG : 0 ≤ ∑ i, g i * (ψ - φ) i ^ 2 / 2 := by
    apply Finset.sum_nonneg
    intro i _
    exact div_nonneg (mul_nonneg (hg i) (sq_nonneg _)) (by norm_num)
  rw [hψ, screenedCost_expand A hA g s φ (ψ - φ) 1, hL]
  nlinarith

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
