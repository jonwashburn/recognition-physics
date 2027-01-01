import RecognitionPhysics.Derivation.Foundation.WilsonFiniteCharacterExpansion

namespace RecognitionPhysics.Derivation.Foundation.WilsonPositiveCharacterComparison

open MeasureTheory
open scoped BigOperators
open WilsonFiniteCharacterExpansion
noncomputable section

variable {P E K : Type*} [Fintype P] [Fintype E] [Fintype K]
  [DecidableEq P]

def closedSheetSum (A : P → E → ℤ) (index : K → ℤ)
    (c : P → K → ℝ) : ℝ :=
  ∑ n : P → K, if ∀ e, charge A (fun p => index (n p)) e = 0
    then ∏ p, c p (n p) else 0

theorem closedSheetSum_nonneg (A : P → E → ℤ) (index : K → ℤ)
    (c : P → K → ℝ) (hc : ∀ p k, 0 ≤ c p k) :
    0 ≤ closedSheetSum A index c := by
  unfold closedSheetSum
  apply Finset.sum_nonneg
  intro n hn
  split_ifs with h
  · exact Finset.prod_nonneg (fun p hp => hc p (n p))
  · exact le_rfl

theorem finite_character_partition_real (A : P → E → ℤ) (index : K → ℤ)
    (c : P → K → ℝ) :
    (∫ x : E → Phase,
      ∏ p, ∑ k, (c p k : ℂ) * fourier (index k) (flux A x p) ∂linkHaar) =
      (closedSheetSum A index c : ℂ) := by
  calc
    _ = ∑ n : P → K, if ∀ e, charge A (fun p => index (n p)) e = 0
        then ∏ p, (c p (n p) : ℂ) else 0 :=
      finite_character_partition (P := P) (E := E) (K := K)
        A index (fun p k => (c p k : ℂ))
    _ = (closedSheetSum A index c : ℂ) := by
      change
        (∑ n : P → K, if ∀ e, charge A (fun p => index (n p)) e = 0
          then ∏ p, (c p (n p) : ℂ) else 0) =
        ((∑ n : P → K, if ∀ e, charge A (fun p => index (n p)) e = 0
          then ∏ p, c p (n p) else 0 : ℝ) : ℂ)
      push_cast
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : ∀ e, charge A (fun p => index (n p)) e = 0
      · rw [if_pos h, if_pos h]
        rw [← Complex.ofReal_prod]
      · rw [if_neg h, if_neg h]
        rfl

theorem closedSheetSum_mono_mul (A : P → E → ℤ) (index : K → ℤ)
    (c d : P → K → ℝ) (α : P → ℝ)
    (hc : ∀ p k, 0 ≤ c p k)
    (hcd : ∀ p k, c p k ≤ α p * d p k) :
    closedSheetSum A index c ≤
      (∏ p, α p) * closedSheetSum A index d := by
  unfold closedSheetSum
  have hprod (n : P → K) :
      (∏ p, c p (n p)) ≤ (∏ p, α p) * ∏ p, d p (n p) := by
    calc
      (∏ p, c p (n p)) ≤ ∏ p, (α p * d p (n p)) := by
        apply Finset.prod_le_prod
        · intro p hp
          exact hc p (n p)
        · intro p hp
          exact hcd p (n p)
      _ = (∏ p, α p) * ∏ p, d p (n p) := by
        rw [Finset.prod_mul_distrib]
  have hterm (n : P → K) :
      (if ∀ e, charge A (fun p => index (n p)) e = 0
        then ∏ p, c p (n p) else 0) ≤
      (∏ p, α p) *
        (if ∀ e, charge A (fun p => index (n p)) e = 0
          then ∏ p, d p (n p) else 0) := by
    by_cases h : ∀ e, charge A (fun p => index (n p)) e = 0
    · rw [if_pos h, if_pos h]
      exact hprod n
    · rw [if_neg h, if_neg h, mul_zero]
  calc
    ∑ n : P → K,
        (if ∀ e, charge A (fun p => index (n p)) e = 0
          then ∏ p, c p (n p) else 0) ≤
      ∑ n : P → K,
        (∏ p, α p) *
          (if ∀ e, charge A (fun p => index (n p)) e = 0
            then ∏ p, d p (n p) else 0) :=
      Finset.sum_le_sum (fun n hn => hterm n)
    _ = (∏ p, α p) *
        ∑ n : P → K,
          (if ∀ e, charge A (fun p => index (n p)) e = 0
            then ∏ p, d p (n p) else 0) := by
      rw [Finset.mul_sum]

end
end RecognitionPhysics.Derivation.Foundation.WilsonPositiveCharacterComparison
