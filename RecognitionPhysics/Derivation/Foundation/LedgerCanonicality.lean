import Mathlib
import RecognitionPhysics.Derivation.Cost

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LedgerCanonicality

open Real Cost

structure AdmissibleCost where
  J : ℝ → ℝ
  reciprocal_sym : ∀ x : ℝ, 0 < x → J x = J (x⁻¹)
  unit_norm : J 1 = 0
  strict_convex : StrictConvexOn ℝ (Set.Ioi 0) J
  continuous : ContinuousOn J (Set.Ioi 0)
  calibration : (deriv (deriv (fun t => J (Real.exp t)))) 0 = 1

structure ConservedCharge (α : Type) where
  charge : α → ℝ

structure ZeroParameterComparisonLedger where
  Carrier : Type
  carrier_nonempty : Nonempty Carrier
  carrier_countable : ∃ (f : ℕ → Carrier), Function.Surjective f
  cost : AdmissibleCost
  charge : ConservedCharge Carrier
  no_free_knobs : ∀ (embed : ℝ → Carrier), ¬ Function.Injective embed
  cost_sufficient : ∀ (x₁ x₂ y : ℝ), 0 < x₁ → 0 < x₂ →
    cost.J x₁ = cost.J x₂ → 0 < y →
    cost.J (x₁ * y) + cost.J (x₁ / y) = cost.J (x₂ * y) + cost.J (x₂ / y)
  has_composition : ∀ x y : ℝ, 0 < x → 0 < y →
    ∃ P : ℝ → ℝ → ℝ,
      cost.J (x * y) + cost.J (x / y) = P (cost.J x) (cost.J y)
  composition_continuous : ∀ x y : ℝ, 0 < x → 0 < y →
    ∃ P : ℝ → ℝ → ℝ, Continuous (Function.uncurry P) ∧
      cost.J (x * y) + cost.J (x / y) = P (cost.J x) (cost.J y)

def neutralSector (L : ZeroParameterComparisonLedger) : Set L.Carrier :=
  { s | L.charge.charge s = 0 }

class HasNeutralStates (L : ZeroParameterComparisonLedger) where
  neutral_nonempty : (neutralSector L).Nonempty

class HasMultilevelComposition (L : ZeroParameterComparisonLedger) where
  levels : ℕ → ℝ
  levels_pos : ∀ k, 0 < levels k
  at_least_three : 0 < levels 0 ∧ 0 < levels 1 ∧ 0 < levels 2

class HasLocalComposition (L : ZeroParameterComparisonLedger)
    extends HasMultilevelComposition L where
  coeff_a : ℕ
  coeff_b : ℕ
  coeff_a_pos : 1 ≤ coeff_a
  coeff_b_pos : 1 ≤ coeff_b
  local_recurrence :
    levels 2 = (coeff_a : ℝ) * levels 1 + (coeff_b : ℝ) * levels 0

end LedgerCanonicality
end Foundation
end RecognitionPhysics.Derivation
