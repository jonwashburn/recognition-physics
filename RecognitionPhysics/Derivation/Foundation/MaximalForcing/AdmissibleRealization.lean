import RecognitionPhysics.Derivation.Foundation.MaximalForcing.Primitive

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace MaximalForcing

universe u

structure AdmissibilityClass (R : Type u) where
  admissible : Set R
  label : String

structure Tightening {R : Type u} (A B : AdmissibilityClass R) where
  subset : ∀ r : R, r ∈ B.admissible -> r ∈ A.admissible
  strict_witness : Prop

def ForcedAfterTightening {R : Type u} (A B : AdmissibilityClass R)
    (C : RealityClaim R) : Prop :=
  Nonempty (Tightening A B) ∧ Forced B.admissible C

theorem forced_of_forced_under_tightening {R : Type u}
    {A B : AdmissibilityClass R} {C : RealityClaim R}
    (hT : Tightening A B) (hA : Forced A.admissible C) :
    Forced B.admissible C := by
  intro r hr
  exact hA r (hT.subset r hr)

theorem tightening_does_work {R : Type u} {A B : AdmissibilityClass R}
    {C : RealityClaim R}
    (hIndep : Independent A.admissible C) (hForced : Forced B.admissible C) :
    ∃ r : R, r ∈ A.admissible ∧ r ∉ B.admissible := by
  obtain ⟨_r0, r1, _h0, h1, _hC0, hnotC1⟩ := hIndep
  exact ⟨r1, h1, fun hr1B => hnotC1 (hForced r1 hr1B)⟩

structure LegitimateTightening {R : Type u} (A B : AdmissibilityClass R) where
  subset : ∀ r : R, r ∈ B.admissible -> r ∈ A.admissible
  does_work : ∃ r : R, r ∈ A.admissible ∧ r ∉ B.admissible
  deeper_law : Prop
  deeper_law_proof : deeper_law
  deeper_law_label : String

def LegitimateTightening.toTightening {R : Type u} {A B : AdmissibilityClass R}
    (L : LegitimateTightening A B) : Tightening A B where
  subset := L.subset
  strict_witness := L.deeper_law

def legitimateTightening_of_flip {R : Type u} {A B : AdmissibilityClass R}
    {C : RealityClaim R}
    (hsub : ∀ r : R, r ∈ B.admissible -> r ∈ A.admissible)
    (hIndep : Independent A.admissible C) (hForced : Forced B.admissible C)
    (law : Prop) (law_proof : law) (law_label : String) :
    LegitimateTightening A B where
  subset := hsub
  does_work := tightening_does_work hIndep hForced
  deeper_law := law
  deeper_law_proof := law_proof
  deeper_law_label := law_label

end MaximalForcing
end Foundation
end RecognitionPhysics.Derivation
