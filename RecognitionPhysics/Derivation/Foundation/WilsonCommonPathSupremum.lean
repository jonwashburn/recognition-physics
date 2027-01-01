import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic

/-!
# A limitation on a uniform estimate

The obstruction concerns the specific supremum in this file.
It does not exclude bounds in expectation or with different quantifiers.
-/

namespace RecognitionPhysics.Derivation.Foundation.WilsonCommonPathSupremum

noncomputable section
open scoped BigOperators

def response {n : ℕ} (q j : Fin (n + 1)) : ℝ := if q = j then 1 else 0

theorem common_path_sum (n : ℕ) (q : Fin (n + 1)) :
    ∑ j, |response q j| ^ 4 = 1 := by
  calc
    _ = |response q q| ^ 4 := by
      apply Finset.sum_eq_single q
      · intro j _ hj
        simp [response, Ne.symm hj]
      · simp
    _ = 1 := by norm_num [response]

theorem coordinate_supremum (n : ℕ) (j : Fin (n + 1)) :
    Finset.univ.sup' Finset.univ_nonempty (fun q => |response q j| ^ 4) = 1 := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro q _
    simp only [response]
    split_ifs <;> norm_num
  · have h := Finset.le_sup' (fun q : Fin (n + 1) => |response q j| ^ 4)
        (Finset.mem_univ j)
    have hj : |response j j| ^ 4 = 1 := by norm_num [response]
    rw [hj] at h
    exact h

theorem common_path_supremum (n : ℕ) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun q : Fin (n + 1) => ∑ j, |response q j| ^ 4) = 1 := by
  simp only [common_path_sum]
  exact Finset.sup'_const _ _

theorem sum_coordinate_suprema (n : ℕ) :
    (∑ j : Fin (n + 1), Finset.univ.sup' Finset.univ_nonempty
      (fun q => |response q j| ^ 4)) = (n + 1 : ℝ) := by
  simp [coordinate_supremum]

theorem no_volume_independent_bound (C : ℝ) :
    ∃ n : ℕ,
      C * Finset.univ.sup' Finset.univ_nonempty
        (fun q : Fin (n + 1) => ∑ j, |response q j| ^ 4) <
      ∑ j : Fin (n + 1), Finset.univ.sup' Finset.univ_nonempty
        (fun q => |response q j| ^ 4) := by
  obtain ⟨n, hn⟩ := exists_nat_gt C
  refine ⟨n, ?_⟩
  rw [common_path_supremum, sum_coordinate_suprema, mul_one]
  linarith

end
end RecognitionPhysics.Derivation.Foundation.WilsonCommonPathSupremum
