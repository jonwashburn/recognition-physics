import Mathlib
import RecognitionPhysics.Derivation.Foundation.LedgerCanonicality
import RecognitionPhysics.Derivation.Foundation.HierarchyEmergence

/-!
# Scale at successive levels

For the last theorem, successive ratios agree, the first exceeds one,
and the third level is the sum of the first two. Their combination
selects the golden ratio.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace HierarchyForcing

open LedgerCanonicality
open HierarchyEmergence

noncomputable def ScalePerturbed (levels : ℕ → ℝ) (j : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  if k ≤ j then levels k else levels k * Real.exp t

theorem scale_perturbed_pos (levels : ℕ → ℝ) (j : ℕ)
    (h_pos : ∀ k, 0 < levels k) (t : ℝ) (k : ℕ) :
    0 < ScalePerturbed levels j t k := by
  unfold ScalePerturbed
  split
  · exact h_pos k
  · exact mul_pos (h_pos k) (Real.exp_pos t)

theorem scale_perturbed_low (levels : ℕ → ℝ) (j : ℕ) (t : ℝ)
    (k : ℕ) (hk : k ≤ j) :
    ScalePerturbed levels j t k = levels k := by
  unfold ScalePerturbed; rw [if_pos hk]

theorem scale_perturbed_family_injective (levels : ℕ → ℝ) (j : ℕ)
    (h_pos : 0 < levels (j + 1)) :
    Function.Injective (ScalePerturbed levels j) := by
  intro t₁ t₂ h
  have h_eval := congr_fun h (j + 1)
  unfold ScalePerturbed at h_eval
  rw [if_neg (by omega : ¬(j + 1 ≤ j)), if_neg (by omega : ¬(j + 1 ≤ j))] at h_eval
  have h_ne : levels (j + 1) ≠ 0 := ne_of_gt h_pos
  exact Real.exp_injective (mul_left_cancel₀ h_ne h_eval)

structure NontrivialMultilevelComposition where
  levels : ℕ → ℝ
  levels_pos : ∀ k, 0 < levels k
  at_least_three : 0 < levels 0 ∧ 0 < levels 1 ∧ 0 < levels 2

theorem uniform_scaling_forced
    (M : NontrivialMultilevelComposition)
    (no_free_scale : ∀ j k,
      M.levels (j + 1) / M.levels j = M.levels (k + 1) / M.levels k)
    (ratio_gt_one : 1 < M.levels 1 / M.levels 0) :
    ∃ σ : ℝ, 1 < σ ∧ ∀ k, M.levels (k + 1) = σ * M.levels k := by
  use M.levels 1 / M.levels 0
  refine ⟨ratio_gt_one, fun k => ?_⟩
  have hk := M.levels_pos k
  have h0 := M.levels_pos 0
  have hratio := no_free_scale k 0
  rw [div_eq_div_iff (ne_of_gt hk) (ne_of_gt h0)] at hratio
  have : M.levels (k + 1) = M.levels 1 / M.levels 0 * M.levels k := by
    field_simp; linarith
  exact this

theorem additive_composition_is_minimal (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    max a b = 1 → a = 1 ∧ b = 1 := by
  intro h
  constructor
  · exact Nat.le_antisymm (by omega) ha
  · exact Nat.le_antisymm (by omega) hb

theorem min_max_achieved : max 1 1 = 1 := by simp

theorem other_pairs_larger (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : ¬(a = 1 ∧ b = 1)) : 2 ≤ max a b := by omega

noncomputable def hierarchy_forced
    (M : NontrivialMultilevelComposition)
    (no_free_scale : ∀ j k,
      M.levels (j + 1) / M.levels j = M.levels (k + 1) / M.levels k)
    (ratio_gt_one : 1 < M.levels 1 / M.levels 0) :
    UniformScaleLadder :=
  { levels := M.levels
    levels_pos := M.levels_pos
    ratio := M.levels 1 / M.levels 0
    ratio_gt_one := ratio_gt_one
    uniform_scaling := fun k => by
      have hk := M.levels_pos k
      have h0 := M.levels_pos 0
      have hratio := no_free_scale k 0
      rw [div_eq_div_iff (ne_of_gt hk) (ne_of_gt h0)] at hratio
      field_simp; linarith }

theorem hierarchy_forced_gives_phi
    (M : NontrivialMultilevelComposition)
    (no_free_scale : ∀ j k,
      M.levels (j + 1) / M.levels j = M.levels (k + 1) / M.levels k)
    (ratio_gt_one : 1 < M.levels 1 / M.levels 0)
    (additive : M.levels 2 = M.levels 1 + M.levels 0) :
    (hierarchy_forced M no_free_scale ratio_gt_one).ratio = PhiForcing.φ :=
  hierarchy_emergence_forces_phi
    (hierarchy_forced M no_free_scale ratio_gt_one)
    additive

end HierarchyForcing
end Foundation
end RecognitionPhysics.Derivation
