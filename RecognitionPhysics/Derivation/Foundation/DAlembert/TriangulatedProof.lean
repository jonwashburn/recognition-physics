import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.DAlembert.Counterexamples
import RecognitionPhysics.Derivation.Foundation.DAlembert.NecessityGates
import RecognitionPhysics.Derivation.Foundation.DAlembert.EntanglementGate
import RecognitionPhysics.Derivation.Foundation.DAlembert.CurvatureGate
import RecognitionPhysics.Derivation.Foundation.DAlembert.FourthGate
import RecognitionPhysics.Derivation.Foundation.DAlembert.Unconditional

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DAlembert
namespace TriangulatedProof

open Real Cost NecessityGates EntanglementGate CurvatureGate Unconditional

inductive CostBranch where
  | flat : CostBranch
  | hyperbolic : CostBranch
  deriving DecidableEq, Repr

theorem Jcost_is_hyperbolic : HasInteraction Cost.Jcost := Jcost_hasInteraction

theorem Fquad_is_flat : ¬ HasInteraction Counterexamples.Fquad := Fquad_noInteraction

theorem RCL_is_entangling : IsEntangling Prcl := Prcl_entangling

theorem additive_not_entangling : ¬ IsEntangling Padd := Padd_not_entangling

theorem interaction_forces_entanglement (F : ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (hCons : ∀ x y : ℝ, 0 < x → 0 < y → F (x * y) + F (x / y) = P (F x) (F y))
    (hNorm : F 1 = 0)
    (hSymm : ∀ x : ℝ, 0 < x → F x = F x⁻¹)
    (hInt : HasInteraction F) :
    IsEntangling P :=
  interaction_implies_entangling F P hCons hNorm hSymm hInt

theorem Jcost_hyperbolic_ODE : SatisfiesHyperbolicODE Gcosh := Gcosh_satisfies_hyperbolic

theorem Fquad_flat_ODE : SatisfiesFlatODE Gquad := Gquad_satisfies_flat

theorem flat_not_hyperbolic : ¬ SatisfiesHyperbolicODE Gquad := Gquad_not_hyperbolic

theorem hyperbolic_not_flat : ¬ SatisfiesFlatODE Gcosh := Gcosh_not_flat

def InteractionForcesHyperbolicODE : Prop :=
  ∀ (F : ℝ → ℝ) (P : ℝ → ℝ → ℝ),
    F 1 = 0 →
    (∀ x : ℝ, 0 < x → F x = F x⁻¹) →
    ContDiff ℝ 2 F →
    deriv (deriv (fun t => F (Real.exp t))) 0 = 1 →
    (∀ x y : ℝ, 0 < x → 0 < y → F (x * y) + F (x / y) = P (F x) (F y)) →
    HasInteraction F →
    SatisfiesHyperbolicODE (fun t => F (Real.exp t))

theorem full_inevitability_triangulated
    (bridge : InteractionForcesHyperbolicODE)
    (F : ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (hNorm : F 1 = 0)
    (hSymm : ∀ x : ℝ, 0 < x → F x = F x⁻¹)
    (hSmooth : ContDiff ℝ 2 F)
    (hCalib : deriv (deriv (fun t => F (Real.exp t))) 0 = 1)
    (hCons : ∀ x y : ℝ, 0 < x → 0 < y → F (x * y) + F (x / y) = P (F x) (F y))
    (hInt : HasInteraction F) :

    IsEntangling P ∧

    SatisfiesHyperbolicODE (fun t => F (Real.exp t)) := by
  constructor

  · exact interaction_forces_entanglement F P hCons hNorm hSymm hInt

  · exact bridge F P hNorm hSymm hSmooth hCalib hCons hInt

theorem P_forced_from_FJ (F : ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (hCons : ∀ x y : ℝ, 0 < x → 0 < y → F (x * y) + F (x / y) = P (F x) (F y))
    (hFJ : ∀ x : ℝ, 0 < x → F x = Cost.Jcost x) :
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → P u v = 2 * u * v + 2 * u + 2 * v := by
  have hJcons : ∀ x y : ℝ, 0 < x → 0 < y →
      Cost.Jcost (x * y) + Cost.Jcost (x / y) = P (Cost.Jcost x) (Cost.Jcost y) := by
    intro x y hx hy
    have h := hCons x y hx hy
    rw [hFJ x hx, hFJ y hy, hFJ (x * y) (mul_pos hx hy), hFJ (x / y) (div_pos hx hy)] at h
    exact h
  exact rcl_unconditional P hJcons

theorem gates_consistent :

    HasInteraction Cost.Jcost ∧
    IsEntangling Prcl ∧
    SatisfiesHyperbolicODE Gcosh ∧
    FourthGate.HasDAlembert Cost.Jcost ∧

    ¬ HasInteraction Counterexamples.Fquad ∧
    ¬ IsEntangling Padd ∧
    SatisfiesFlatODE Gquad ∧
    ¬ FourthGate.HasDAlembert Counterexamples.Fquad := by
  exact ⟨Jcost_hasInteraction, Prcl_entangling, Gcosh_satisfies_hyperbolic,
         FourthGate.Jcost_has_dAlembert_structure,
         Fquad_noInteraction, Padd_not_entangling, Gquad_satisfies_flat,
         FourthGate.Fquad_not_dAlembert_structure⟩

theorem full_inevitability_four_gates (F : ℝ → ℝ) (P : ℝ → ℝ → ℝ)
    (hNorm : F 1 = 0)
    (hSymm : ∀ x : ℝ, 0 < x → F x = F x⁻¹)
    (hSmooth : ContDiff ℝ 2 F)
    (hCalib : deriv (deriv (fun t => F (Real.exp t))) 0 = 1)
    (hCons : ∀ x y : ℝ, 0 < x → 0 < y → F (x * y) + F (x / y) = P (F x) (F y))
    (hDA : FourthGate.HasDAlembert F) :

    (∀ x : ℝ, 0 < x → F x = Cost.Jcost x) ∧

    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → P u v = 2 * u * v + 2 * u + 2 * v) := by
  constructor
  ·
    exact FourthGate.dAlembert_forces_Jcost F hNorm hSymm hSmooth hCalib hDA
  ·
    have hFJ := FourthGate.dAlembert_forces_Jcost F hNorm hSymm hSmooth hCalib hDA
    exact P_forced_from_FJ F P hCons hFJ

theorem gates_equivalent_for_Jcost :
    HasInteraction Cost.Jcost ↔
    (∃ P, (∀ x y, 0 < x → 0 < y →
      Cost.Jcost (x*y) + Cost.Jcost (x/y) = P (Cost.Jcost x) (Cost.Jcost y)) ∧
      IsEntangling P) := by
  constructor
  · intro _
    use Prcl
    refine ⟨?_, Prcl_entangling⟩
    intro x y hx hy

    have h := J_computes_P x y hx hy

    unfold Prcl
    linarith
  · intro ⟨_, _, _⟩
    exact Jcost_hasInteraction

end TriangulatedProof
end DAlembert
end Foundation
end RecognitionPhysics.Derivation
