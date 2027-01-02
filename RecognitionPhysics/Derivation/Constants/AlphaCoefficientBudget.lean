import RecognitionPhysics.Derivation.Constants.AlphaTailMinimum
import RecognitionPhysics.Derivation.Constants.FiniteCorrectionFreedom

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (delta_1 delta_n VoxelSeamCorrection n_fold_configs)
open FiniteCorrectionFreedom (uniform sum_uniform count_positive)

/-- Use the given coefficient sums without changing the number of terms. -/
def totals (p : ∀ j, VoxelSeamCorrection j) (n : ℕ) : ℝ :=
  delta_n n (p n)

def coefficientCost (p q : ∀ j, VoxelSeamCorrection j) (j : ℕ) : ℝ :=
  ∑ i : Fin (n_fold_configs j), |q j i - p j i|

def CoefficientBudget (p q : ∀ j, VoxelSeamCorrection j) (r : ℝ) : Prop :=
  ∀ n, ∑ i ∈ Finset.range n, coefficientCost p q (i+2) ≤ r

theorem aggregate_bound {p q : ∀ j, VoxelSeamCorrection j} {r : ℝ}
    (h : CoefficientBudget p q r) : Budget (totals p) (totals q) r := by
  intro n
  refine le_trans (Finset.sum_le_sum ?_) (h n)
  intro j _
  rw [totals, totals, delta_n, delta_n, ← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

def addUniform (p : ∀ j, VoxelSeamCorrection j) (k : ℕ) (c : ℝ)
    (j : ℕ) : VoxelSeamCorrection j :=
  fun i => p j i + if k + 2 = j then uniform j c i else 0

theorem untouched (p : ∀ j, VoxelSeamCorrection j) (k : ℕ) (c : ℝ)
    {j : ℕ} (h : k + 2 ≠ j) : addUniform p k c j = p j := by
  funext i
  simp only [addUniform, if_neg h, add_zero]

theorem uniform_totals (p : ∀ j, VoxelSeamCorrection j) (k : ℕ) (c : ℝ) :
    totals (addUniform p k c) = addOrder (totals p) k c := by
  funext j
  by_cases h : k + 2 = j
  · simp only [totals, delta_n, addUniform, if_pos h, Finset.sum_add_distrib, addOrder]
    exact congrArg (fun x => totals p j + x) (sum_uniform j c)
  · rw [unchanged _ _ _ h, totals, untouched _ _ _ h]
    rfl

theorem uniform_cost (p : ∀ j, VoxelSeamCorrection j) (k : ℕ) (c : ℝ) (j : ℕ) :
    coefficientCost p (addUniform p k c) j = if k + 2 = j then |c| else 0 := by
  by_cases h : k+2 = j
  · have t : 0 < (n_fold_configs j : ℝ) := by exact_mod_cast count_positive j
    simp only [coefficientCost,addUniform,if_pos h,add_sub_cancel_left,uniform,
      abs_div,abs_of_pos t,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_div_cancel₀ _ (ne_of_gt t)
  · simp only [if_neg h,coefficientCost,untouched _ _ _ h,sub_self,abs_zero,Finset.sum_const_zero]

theorem uniform_budget (p : ∀ j, VoxelSeamCorrection j) (k : ℕ) (c : ℝ) :
    CoefficientBudget p (addUniform p k c) |c| := by
  intro n
  simp only [uniform_cost, Nat.add_right_cancel_iff, Finset.sum_ite_eq]
  split
  · exact le_rfl
  · exact abs_nonneg _

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions
