import Mathlib

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace QuotientSelection

variable {X C : Type*}

def ObsEquiv (F : Set (X → C)) (x y : X) : Prop := ∀ f ∈ F, f x = f y

theorem obsEquiv_refl (F : Set (X → C)) (x : X) : ObsEquiv F x x := fun _ _ => rfl

theorem obsEquiv_symm (F : Set (X → C)) {x y : X} (h : ObsEquiv F x y) : ObsEquiv F y x :=
  fun f hf => (h f hf).symm

theorem obsEquiv_trans (F : Set (X → C)) {x y z : X}
    (hxy : ObsEquiv F x y) (hyz : ObsEquiv F y z) : ObsEquiv F x z :=
  fun f hf => (hxy f hf).trans (hyz f hf)

def obsSetoid (F : Set (X → C)) : Setoid X where
  r := ObsEquiv F
  iseqv := ⟨obsEquiv_refl F, obsEquiv_symm F, obsEquiv_trans F⟩

abbrev PhysicalQuotient (F : Set (X → C)) : Type _ := Quotient (obsSetoid F)

def proj (F : Set (X → C)) : X → PhysicalQuotient F := Quotient.mk (obsSetoid F)

theorem forced_iff (F : Set (X → C)) (x y : X) :
    proj F x = proj F y ↔ ObsEquiv F x y :=
  Quotient.eq

theorem observable_descends (F : Set (X → C)) (f : X → C) (hf : f ∈ F) :
    ∃ g : PhysicalQuotient F → C, ∀ x, g (proj F x) = f x := by
  refine ⟨Quotient.lift f (fun a b hab => hab f hf), ?_⟩
  intro x
  rfl

theorem proj_injective_of_separating (F : Set (X → C))
    (hsep : ∀ x y, ObsEquiv F x y → x = y) : Function.Injective (proj F) := by
  intro x y h
  exact hsep x y ((forced_iff F x y).mp h)

theorem identified_of_obsEquiv (F : Set (X → C)) {x y : X} (h : ObsEquiv F x y) :
    proj F x = proj F y :=
  (forced_iff F x y).mpr h

theorem gauge_from_indistinguishability (F : Set (X → C)) :
    (∀ x y : X, proj F x = proj F y ↔ ObsEquiv F x y)
      ∧ (∀ f ∈ F, ∃ g : PhysicalQuotient F → C, ∀ x, g (proj F x) = f x)
      ∧ ((∀ x y, ObsEquiv F x y → x = y) → Function.Injective (proj F)) :=
  ⟨forced_iff F, fun f hf => observable_descends F f hf, proj_injective_of_separating F⟩

end QuotientSelection
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
