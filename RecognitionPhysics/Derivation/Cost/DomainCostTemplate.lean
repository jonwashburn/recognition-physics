import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Cost

namespace RecognitionPhysics.Derivation
namespace Cost
namespace DomainCostTemplate

open Constants
open Cost

noncomputable section

noncomputable def domainCost (m e : ℝ) : ℝ := Jcost (m / e)

theorem domainCost_at_eq {r : ℝ} (h : r ≠ 0) : domainCost r r = 0 := by
  unfold domainCost
  rw [div_self h]
  exact Jcost_unit0

theorem domainCost_nonneg {m e : ℝ} (hm : 0 < m) (he : 0 < e) :
    0 ≤ domainCost m e := by
  unfold domainCost
  exact Jcost_nonneg (div_pos hm he)

noncomputable def canonicalThreshold : ℝ := phi - 3 / 2

theorem canonicalThreshold_pos : 0 < canonicalThreshold := by
  unfold canonicalThreshold
  linarith [phi_gt_onePointFive]

structure DomainCostFacts : Prop where
  cost_at_eq : ∀ r : ℝ, r ≠ 0 → domainCost r r = 0
  cost_nonneg : ∀ m e : ℝ, 0 < m → 0 < e → 0 ≤ domainCost m e
  threshold_pos : 0 < canonicalThreshold

theorem domainCostFacts_holds : DomainCostFacts where
  cost_at_eq := fun _ h => domainCost_at_eq h
  cost_nonneg := fun _ _ hm he => domainCost_nonneg hm he
  threshold_pos := canonicalThreshold_pos

theorem domainCost_is_jcost (m e : ℝ) : domainCost m e = Jcost (m / e) := rfl

end

end DomainCostTemplate
end Cost
end RecognitionPhysics.Derivation
