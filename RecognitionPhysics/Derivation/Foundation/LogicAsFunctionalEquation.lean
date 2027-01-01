import Mathlib
import RecognitionPhysics.Derivation.Foundation.DAlembert.Inevitability
import RecognitionPhysics.Derivation.Cost.FunctionalEquation

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LogicAsFunctionalEquation

open Real
open RecognitionPhysics.Derivation.Foundation.DAlembert.Inevitability

abbrev ComparisonOperator := ℝ → ℝ → ℝ

@[simp] def derivedCost (C : ComparisonOperator) : ℝ → ℝ :=
  fun r => C r 1

def Identity (C : ComparisonOperator) : Prop :=
  ∀ x : ℝ, 0 < x → C x x = 0

def NonContradiction (C : ComparisonOperator) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y → C x y = C y x

def ExcludedMiddle (C : ComparisonOperator) : Prop :=
  ContinuousOn (Function.uncurry C) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))

def ScaleInvariant (C : ComparisonOperator) : Prop :=
  ∀ x y lam : ℝ, 0 < x → 0 < y → 0 < lam →
    C (lam * x) (lam * y) = C x y

def RouteIndependence (C : ComparisonOperator) : Prop :=
  ∃ P : ℝ → ℝ → ℝ,

    (∃ a b c d e f : ℝ, ∀ u v, P u v = a + b*u + c*v + d*u*v + e*u^2 + f*v^2) ∧

    (∀ u v, P u v = P v u) ∧

    (∀ x y : ℝ, 0 < x → 0 < y →
       derivedCost C (x * y) + derivedCost C (x / y)
       = P (derivedCost C x) (derivedCost C y))

def NonTrivial (C : ComparisonOperator) : Prop :=
  ∃ x : ℝ, 0 < x ∧ derivedCost C x ≠ 0

structure SatisfiesLawsOfLogic (C : ComparisonOperator) : Prop where
  identity            : Identity C
  non_contradiction   : NonContradiction C
  excluded_middle     : ExcludedMiddle C
  scale_invariant     : ScaleInvariant C
  route_independence  : RouteIndependence C
  non_trivial         : NonTrivial C

abbrev LawOfLogic (C : ComparisonOperator) : Prop :=
  SatisfiesLawsOfLogic C

theorem lawOfLogic_iff (C : ComparisonOperator) :
    LawOfLogic C ↔
      Identity C ∧
      NonContradiction C ∧
      ExcludedMiddle C ∧
      ScaleInvariant C ∧
      RouteIndependence C ∧
      NonTrivial C := by
  constructor
  · intro h
    exact ⟨h.identity, h.non_contradiction, h.excluded_middle,
      h.scale_invariant, h.route_independence, h.non_trivial⟩
  · rintro ⟨hId, hNC, hEM, hSI, hRI, hNT⟩
    exact
      { identity := hId
        non_contradiction := hNC
        excluded_middle := hEM
        scale_invariant := hSI
        route_independence := hRI
        non_trivial := hNT }

theorem identity_implies_normalized (C : ComparisonOperator)
    (hId : Identity C) :
    IsNormalized (derivedCost C) := by
  unfold IsNormalized derivedCost
  exact hId 1 one_pos

theorem non_contradiction_and_scale_imply_reciprocal
    (C : ComparisonOperator)
    (hNC : NonContradiction C)
    (hSI : ScaleInvariant C) :
    IsSymmetric (derivedCost C) := by
  intro x hx
  have hxinv : (0 : ℝ) < x⁻¹ := inv_pos.mpr hx
  have hx_ne : (x : ℝ) ≠ 0 := ne_of_gt hx

  have h1 : C x 1 = C 1 x := hNC x 1 hx one_pos

  have h2 : C 1 x = C (x⁻¹ * 1) (x⁻¹ * x) :=
    (hSI 1 x x⁻¹ one_pos hx hxinv).symm

  have h3 : C (x⁻¹ * 1) (x⁻¹ * x) = C x⁻¹ 1 := by
    rw [mul_one, inv_mul_cancel₀ hx_ne]
  show derivedCost C x = derivedCost C x⁻¹
  unfold derivedCost
  exact h1.trans (h2.trans h3)

theorem excluded_middle_implies_continuous
    (C : ComparisonOperator)
    (hEM : ExcludedMiddle C) :
    ContinuousOn (derivedCost C) (Set.Ioi 0) := by

  have h_pair_cont : Continuous (fun s : ℝ => ((s, (1 : ℝ)) : ℝ × ℝ)) :=
    continuous_id.prodMk continuous_const
  have h_pair_on : ContinuousOn (fun s : ℝ => ((s, (1 : ℝ)) : ℝ × ℝ))
      (Set.Ioi (0 : ℝ)) :=
    h_pair_cont.continuousOn

  have h_maps : Set.MapsTo (fun s : ℝ => ((s, (1 : ℝ)) : ℝ × ℝ))
      (Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    intro s hs
    refine ⟨?_, ?_⟩
    · exact hs
    · show (0 : ℝ) < 1
      exact one_pos

  have h_comp : ContinuousOn
      ((Function.uncurry C) ∘ fun s : ℝ => ((s, (1 : ℝ)) : ℝ × ℝ))
      (Set.Ioi (0 : ℝ)) :=
    hEM.comp h_pair_on h_maps

  have h_eq : ((Function.uncurry C) ∘ fun s : ℝ => ((s, (1 : ℝ)) : ℝ × ℝ))
              = derivedCost C := by
    funext s
    rfl
  rw [h_eq] at h_comp
  exact h_comp

theorem route_independence_implies_multiplicative_consistency
    (C : ComparisonOperator)
    (hRI : RouteIndependence C) :
    ∃ P : ℝ → ℝ → ℝ,
      (∃ a b c d e f : ℝ, ∀ u v, P u v = a + b*u + c*v + d*u*v + e*u^2 + f*v^2) ∧
      (∀ u v, P u v = P v u) ∧
      HasMultiplicativeConsistency (derivedCost C) P := by
  obtain ⟨P, hPoly, hSym, hCons⟩ := hRI
  refine ⟨P, hPoly, hSym, ?_⟩
  intro x y hx hy
  exact hCons x y hx hy

theorem laws_of_logic_imply_dalembert_hypotheses
    (C : ComparisonOperator) (hLaws : SatisfiesLawsOfLogic C) :
    IsNormalized (derivedCost C) ∧
    IsSymmetric (derivedCost C) ∧
    (∃ P : ℝ → ℝ → ℝ,
      (∃ a b c d e f : ℝ, ∀ u v, P u v = a + b*u + c*v + d*u*v + e*u^2 + f*v^2) ∧
      (∀ u v, P u v = P v u) ∧
      HasMultiplicativeConsistency (derivedCost C) P) ∧
    ContinuousOn (derivedCost C) (Set.Ioi 0) ∧
    (∃ x : ℝ, 0 < x ∧ derivedCost C x ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact identity_implies_normalized C hLaws.identity
  · exact non_contradiction_and_scale_imply_reciprocal C
      hLaws.non_contradiction hLaws.scale_invariant
  · exact route_independence_implies_multiplicative_consistency C
      hLaws.route_independence
  · exact excluded_middle_implies_continuous C hLaws.excluded_middle
  · exact hLaws.non_trivial

theorem RCL_is_unique_functional_form_of_logic
    (C : ComparisonOperator) (hLaws : SatisfiesLawsOfLogic C) :
    ∃ (P : ℝ → ℝ → ℝ) (c : ℝ),
      HasMultiplicativeConsistency (derivedCost C) P ∧
      (∀ u v, P u v = 2*u + 2*v + c*u*v) := by
  obtain ⟨hNorm, _hSym, ⟨P, hPoly, hSymP, hCons⟩, hCont, hNontriv⟩ :=
    laws_of_logic_imply_dalembert_hypotheses C hLaws
  obtain ⟨c, hP_form, _⟩ :=
    bilinear_family_forced (derivedCost C) P hNorm hCons hPoly hSymP hNontriv hCont
  exact ⟨P, c, hCons, hP_form⟩

open Cost Cost.FunctionalEquation in

theorem J_is_unique_cost_under_logic
    (C : ComparisonOperator) (hLaws : SatisfiesLawsOfLogic C)
    [AczelSmoothnessPackage]

    (hRCL : SatisfiesCompositionLaw (derivedCost C))

    (hCalib : IsCalibrated (derivedCost C)) :
    ∀ x : ℝ, 0 < x → derivedCost C x = Cost.Jcost x := by
  obtain ⟨hNorm, hSym, _, hCont, _⟩ :=
    laws_of_logic_imply_dalembert_hypotheses C hLaws

  have hRecip : IsReciprocalCost (derivedCost C) := by
    intro x hx
    exact hSym x hx
  exact law_of_logic_forces_jcost (derivedCost C) hRecip hNorm hRCL hCalib hCont

theorem law_of_logic_forces_recognition_composition_law
    (C : ComparisonOperator) (hLogic : LawOfLogic C) :
    ∃ (P : ℝ → ℝ → ℝ) (c : ℝ),
      HasMultiplicativeConsistency (derivedCost C) P ∧
      (∀ u v, P u v = 2*u + 2*v + c*u*v) := by
  exact RCL_is_unique_functional_form_of_logic C hLogic

theorem law_of_logic_forces_canonical_cost
    (C : ComparisonOperator) (hLogic : LawOfLogic C)
    [Cost.FunctionalEquation.AczelSmoothnessPackage]
    (hRCL : Cost.FunctionalEquation.SatisfiesCompositionLaw (derivedCost C))
    (hCalib : Cost.FunctionalEquation.IsCalibrated (derivedCost C)) :
    ∀ x : ℝ, 0 < x → derivedCost C x = Cost.Jcost x := by
  exact J_is_unique_cost_under_logic C hLogic hRCL hCalib

end LogicAsFunctionalEquation
end Foundation
end RecognitionPhysics.Derivation
