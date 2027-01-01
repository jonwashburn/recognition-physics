import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.HeldSelfRead

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.HeldStability

open RecognitionPhysics.Derivation.Cost
open RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.HeldSelfRead

theorem held_value_is_cheapest (W v h : ℝ) (hW : 0 ≤ W) : heldPotential W v 0 ≤ heldPotential W v h := by
  rw [heldPotential_zero]
  exact heldPotential_nonneg W v h hW

theorem sum_of_costs_is_never_below_balance {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, 0 < x i) : 0 ≤ ∑ i ∈ s, w i * Jcost (x i) :=
  Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (Jcost_nonneg (hx i hi)))

theorem balance_costs_nothing {ι : Type*} (s : Finset ι) (w : ι → ℝ) : ∑ i ∈ s, w i * Jcost 1 = 0 := by
  simp [Jcost_unit0]

noncomputable def filedBound : ℝ := 128.67

noncomputable def filedBoundError : ℝ := 0.9

noncomputable def measuredRest : ℝ := 125.13

noncomputable def measuredRestError : ℝ := 0.11

noncomputable def measuredCellQuartic : ℝ := -0.0107

noncomputable def measuredCellQuarticError : ℝ := 0.004

theorem filed_bound_misses :
    measuredRest < filedBound ∧ 9 * (filedBoundError ^ 2 + measuredRestError ^ 2) < (filedBound - measuredRest) ^ 2 := by
  unfold measuredRest filedBound filedBoundError measuredRestError
  constructor <;> norm_num

theorem no_nonneg_self_read_meets_the_cell (l : ℝ) (hl : 0 ≤ l) :
    measuredCellQuartic + 2 * measuredCellQuarticError < l := by
  unfold measuredCellQuartic measuredCellQuarticError
  linarith

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.HeldStability
