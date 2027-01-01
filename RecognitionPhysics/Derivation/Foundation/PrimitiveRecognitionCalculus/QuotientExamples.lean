import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.QuotientSelection

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace QuotientExamples

open QuotientSelection

abbrev PhaseState := ℤ

theorem empty_observable_phase_quotient (x y : PhaseState) :
    proj (X := PhaseState) (C := ℤ) (∅ : Set (PhaseState → ℤ)) x
      = proj (X := PhaseState) (C := ℤ) (∅ : Set (PhaseState → ℤ)) y := by
  apply identified_of_obsEquiv
  intro f hf
  cases hf

theorem separating_gauge_family_injective :
    Function.Injective (proj (X := ℤ) (C := ℤ) (Set.univ : Set (ℤ → ℤ))) := by
  apply proj_injective_of_separating
  intro x y h
  exact h (fun z => z) (by simp)

theorem projective_state_display {State Obs : Type*} (F : Set (State → Obs)) (x y : State) :
    proj F x = proj F y ↔ ObsEquiv F x y :=
  forced_iff F x y

theorem quotient_examples_headline :
    (∀ x y : PhaseState,
      proj (X := PhaseState) (C := ℤ) (∅ : Set (PhaseState → ℤ)) x
        = proj (X := PhaseState) (C := ℤ) (∅ : Set (PhaseState → ℤ)) y)
      ∧ Function.Injective (proj (X := ℤ) (C := ℤ) (Set.univ : Set (ℤ → ℤ)))
      ∧ (∀ {State Obs : Type*} (F : Set (State → Obs)) (x y : State),
          proj F x = proj F y ↔ ObsEquiv F x y) :=
  ⟨empty_observable_phase_quotient, separating_gauge_family_injective,
    fun {State} {Obs} F x y => projective_state_display (State := State) (Obs := Obs) F x y⟩

end QuotientExamples
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
