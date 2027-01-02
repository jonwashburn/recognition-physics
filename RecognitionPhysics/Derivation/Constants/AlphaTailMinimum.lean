import RecognitionPhysics.Derivation.Constants.AlphaTailChange

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (delta_1)

/-- Change one higher term without touching any other order. -/
def addOrder (d : ℕ → ℝ) (k : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  d j + if k + 2 = j then c else 0

theorem unchanged (d : ℕ → ℝ) (k : ℕ) (c : ℝ) {j : ℕ} (hj : k + 2 ≠ j) :
    addOrder d k c j = d j := by simp [addOrder,hj]

theorem single_change (d : ℕ → ℝ) (k : ℕ) (c : ℝ) (n : ℕ) :
    changeSum d (addOrder d k c) n = if k < n then c else 0 := by
  simp only [changeSum, addOrder, add_sub_cancel_left, Nat.add_right_cancel_iff]
  simp only [Finset.sum_ite_eq, Finset.mem_range]

theorem single_limit (d : ℕ → ℝ) (k : ℕ) (c : ℝ) :
    Tendsto (changeSum d (addOrder d k c)) atTop (nhds c) := by
  rw [← tendsto_add_atTop_iff_nat (k+1)]
  apply Tendsto.congr _ tendsto_const_nhds
  intro n
  rw [single_change, if_pos (by omega : k < n + (k+1))]

theorem single_budget (d : ℕ → ℝ) (k : ℕ) (c : ℝ) :
    Budget d (addOrder d k c) |c| := by
  intro n
  simp only [addOrder, add_sub_cancel_left, Nat.add_right_cancel_iff, apply_ite abs, abs_zero]
  rw [Finset.sum_ite_eq]
  split
  · exact le_rfl
  · exact abs_nonneg _

/-- After any fixed prefix the exact minimum sum of absolute changes
is attained with a single later term, for an arbitrary old stream. -/
theorem minimum_change {d : ℕ → ℝ} {x : ℝ} (hd : d 1 = delta_1)
    (hp : Tendsto (precision d) atTop (nhds x)) (k : ℕ) (y r : ℝ) :
    (∃ e : ℕ → ℝ, (∀ j ≤ k+1, e j = d j) ∧
      Tendsto (spectral e) atTop (nhds y) ∧ Budget d e r) ↔
      |separation - (x-y)| ≤ r := by
  constructor
  · rintro ⟨e,h,hs,hb⟩
    exact cost_lower ((h 1 (by omega)).trans hd) hp hs hb
  · intro h
    let c := separation - (x-y)
    have he : addOrder d k c 1 = delta_1 := (unchanged _ _ _ (by omega)).trans hd
    refine ⟨addOrder d k c, fun j hj => unchanged _ _ _ (by omega),?_,?_⟩
    · exact (changed_limit_iff he hp).mpr (single_limit d k c)
    · exact fun n => le_trans (single_budget d k c n) h

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions
