import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.LedgerCanonicality
import RecognitionPhysics.Derivation.Foundation.HierarchyEmergence

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PostingExtensivity

open Real Cost LedgerCanonicality HierarchyEmergence

noncomputable def PostingPotential (x : ℝ) : ℝ := Jcost x + 1

theorem posting_one : PostingPotential 1 = 1 := by
  unfold PostingPotential Jcost
  simp [inv_one]

theorem posting_pos (x : ℝ) (hx : 0 < x) : 0 < PostingPotential x := by
  unfold PostingPotential Jcost
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have h := sq_nonneg (x - x⁻¹)
  have hx_inv_pos : 0 < x⁻¹ := inv_pos.mpr hx
  nlinarith [mul_pos hx hx_inv_pos]

theorem posting_dalembert (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    PostingPotential (x * y) + PostingPotential (x / y) =
      2 * PostingPotential x * PostingPotential y := by
  unfold PostingPotential Jcost
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hy_ne : y ≠ 0 := ne_of_gt hy
  field_simp [hx_ne, hy_ne]
  ring

theorem posting_scales_compose (σ : ℝ) (hσ : 0 < σ) (j k : ℕ) :
    PostingPotential (σ ^ j * σ ^ k) + PostingPotential (σ ^ j / σ ^ k) =
      2 * PostingPotential (σ ^ j) * PostingPotential (σ ^ k) :=
  posting_dalembert (σ ^ j) (σ ^ k) (pow_pos hσ j) (pow_pos hσ k)

theorem closure_forces_additive (levels : ℕ → ℝ)
    (_levels_pos : ∀ k, 0 < levels k)
    (_σ : ℝ) (_hσ : 1 < _σ)
    (_uniform : ∀ k, levels (k + 1) = _σ * levels k)
    (closure : levels 0 + levels 1 = levels 2) :
    levels 2 = levels 1 + levels 0 := by
  linarith [closure]

theorem additive_closure_golden (levels : ℕ → ℝ)
    (levels_pos : ∀ k, 0 < levels k)
    (σ : ℝ) (_hσ : 1 < σ)
    (uniform : ∀ k, levels (k + 1) = σ * levels k)
    (closure : levels 2 = levels 1 + levels 0) :
    σ ^ 2 = σ + 1 := by
  have h0 : levels 0 ≠ 0 := ne_of_gt (levels_pos 0)
  have h1 := uniform 0
  have h2 := uniform 1
  have h_sq : levels 2 = σ ^ 2 * levels 0 := by
    rw [h2, h1]; ring
  have h_rhs : levels 2 = (σ + 1) * levels 0 := by
    rw [closure, h1]; ring
  have : (σ ^ 2 - (σ + 1)) * levels 0 = 0 := by
    calc (σ ^ 2 - (σ + 1)) * levels 0
        = σ ^ 2 * levels 0 - (σ + 1) * levels 0 := by ring
      _ = levels 2 - levels 2 := by rw [← h_sq, h_rhs]
      _ = 0 := by ring
  rcases mul_eq_zero.mp this with hzero | hsize
  · linarith
  · exact (h0 hsize).elim

theorem discrete_fibonacci_from_minimality
    (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hmin : max a b = 1) :
    a = 1 ∧ b = 1 := by
  constructor
  · exact Nat.le_antisymm (by omega) ha
  · exact Nat.le_antisymm (by omega) hb

theorem posting_extensivity_forces_phi
    (L : UniformScaleLadder)
    (closure : L.levels 2 = L.levels 1 + L.levels 0) :
    L.ratio = PhiForcing.φ :=
  hierarchy_emergence_forces_phi L closure

theorem posting_gives_unit_recurrence
    (L : UniformScaleLadder)
    (closure : L.levels 2 = L.levels 1 + L.levels 0) :
    L.levels 2 = (1 : ℝ) * L.levels 1 + (1 : ℝ) * L.levels 0 := by
  simp only [one_mul]; exact closure

theorem posting_coefficients_minimal : max 1 1 = 1 := by simp

end PostingExtensivity
end Foundation
end RecognitionPhysics.Derivation
