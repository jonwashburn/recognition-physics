import Mathlib

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace ObservableFloor

def ObservableFloorWitness (K : Type*) (r : K → K → Prop) : Prop :=
  ∃ x y : K, ¬ r x y

theorem observable_iff_bare_for_eq (K : Type*) :
    ObservableFloorWitness K (fun x y => x = y) ↔ ∃ x y : K, x ≠ y :=
  Iff.rfl

theorem bare_distinction_does_not_imply_observable_distinction :
    ∃ (K : Type) (r : K → K → Prop),
      (∃ x y : K, x ≠ y) ∧ ¬ ObservableFloorWitness K r := by
  refine ⟨ℝ, (fun _ _ => True), ⟨?_, ?_⟩⟩
  · exact ⟨0, 1, by norm_num⟩
  · rintro ⟨x, y, hxy⟩
    exact hxy trivial

structure ObservableFloorCert : Prop where

  equality_case :
    ∀ K : Type*, ObservableFloorWitness K (fun x y => x = y) ↔
      ∃ x y : K, x ≠ y

  raw_inequality_not_physical :
    ∃ (K : Type) (r : K → K → Prop),
      (∃ x y : K, x ≠ y) ∧ ¬ ObservableFloorWitness K r

theorem observableFloorWitness_of_setoid
    {K : Type*} (s : Setoid K) (h : ∃ x y : K, ¬ s.r x y) :
    ObservableFloorWitness K s.r :=
  h

theorem quotient_nontrivial_iff_observableFloor
    {K : Type*} (s : Setoid K) :
    (∃ a b : Quotient s, a ≠ b) ↔ ObservableFloorWitness K s.r := by
  constructor
  · rintro ⟨a, b, hne⟩
    refine Quotient.inductionOn₂ a b ?_ hne
    intro x y hne'
    refine ⟨x, y, ?_⟩
    intro hxy
    exact hne' (Quotient.sound hxy)
  · rintro ⟨x, y, hxy⟩
    refine ⟨Quotient.mk s x, Quotient.mk s y, ?_⟩
    intro hq
    exact hxy (Quotient.exact hq)

theorem observableFloorCert : ObservableFloorCert where
  equality_case := observable_iff_bare_for_eq
  raw_inequality_not_physical :=
    bare_distinction_does_not_imply_observable_distinction

end ObservableFloor
end Foundation
end RecognitionPhysics.Derivation
