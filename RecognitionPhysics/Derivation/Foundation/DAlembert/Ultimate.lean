import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Cost.FunctionalEquation
import RecognitionPhysics.Derivation.Foundation.DAlembert.Unconditional

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DAlembert
namespace Ultimate

open Real Cost FunctionalEquation Unconditional

def IsSymmetricComparison (F : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → F x = F x⁻¹

def IsNormalizedCost (F : ℝ → ℝ) : Prop := F 1 = 0

def HasMultiplicativeConsistency (F : ℝ → ℝ) : Prop :=
  ∃ P : ℝ → ℝ → ℝ, ∀ x y : ℝ, 0 < x → 0 < y →
    F (x * y) + F (x / y) = P (F x) (F y)

theorem ultimate_inevitability :

    IsSymmetricComparison Cost.Jcost ∧
    IsNormalizedCost Cost.Jcost ∧
    HasMultiplicativeConsistency Cost.Jcost ∧

    (∀ x : ℝ, 0 < x → Cost.Jcost x = (x + x⁻¹) / 2 - 1) ∧
    (∀ P : ℝ → ℝ → ℝ,
      (∀ x y, 0 < x → 0 < y → Cost.Jcost (x*y) + Cost.Jcost (x/y) = P (Cost.Jcost x) (Cost.Jcost y)) →
      ∀ u v, 0 ≤ u → 0 ≤ v → P u v = 2*u*v + 2*u + 2*v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩

  · intro x hx
    show Cost.Jcost x = Cost.Jcost x⁻¹
    unfold Cost.Jcost
    rw [inv_inv]
    ring

  · show Cost.Jcost 1 = 0
    unfold Cost.Jcost
    norm_num

  · use fun u v => 2*u*v + 2*u + 2*v
    intro x y hx hy
    exact J_computes_P x y hx hy

  · intro x _
    simp only [Cost.Jcost]

  · exact rcl_unconditional

theorem symmetry_is_essential :
    ¬ IsSymmetricComparison (fun x => x - 1) := by
  intro h
  have := h 2 (by norm_num : (0 : ℝ) < 2)
  norm_num at this

theorem normalization_is_essential :
    ¬ IsNormalizedCost (fun x => (x + x⁻¹) / 2) := by
  intro h
  simp [IsNormalizedCost] at h

theorem consistency_defines_composition :
    HasMultiplicativeConsistency Cost.Jcost := by
  use fun u v => 2*u*v + 2*u + 2*v
  intro x y hx hy
  exact J_computes_P x y hx hy

theorem rcl_is_inevitable :
    ∀ P : ℝ → ℝ → ℝ,
    (∀ x y, 0 < x → 0 < y →
      Cost.Jcost (x*y) + Cost.Jcost (x/y) = P (Cost.Jcost x) (Cost.Jcost y)) →
    ∀ u v, 0 ≤ u → 0 ≤ v →
      P u v = 2*u*v + 2*u + 2*v :=
  rcl_unconditional

end Ultimate
end DAlembert
end Foundation
end RecognitionPhysics.Derivation
