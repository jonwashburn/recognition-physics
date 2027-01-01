import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.SameDiff

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus

def sameSetoid (J : TraceJudgment) (T : Trace) : Setoid Endpoint where
  r := J.same T
  iseqv := {
    refl := J.same_refl_proof T
    symm := by
      intro a b h
      exact J.same_symm_proof T h
    trans := by
      intro a b c hab hbc
      exact J.same_trans_proof T hab hbc
  }

def EndpointClass (J : TraceJudgment) (T : Trace) : Type :=
  Quot (sameSetoid J T)

def endpointClassOf (J : TraceJudgment) (T : Trace)
    (a : Endpoint) : EndpointClass J T :=
  Quot.mk (sameSetoid J T) a

theorem endpointClass_eq_of_same
    (J : TraceJudgment) (T : Trace) {a b : Endpoint}
    (h : J.same T a b) :
    endpointClassOf J T a = endpointClassOf J T b :=
  Quot.sound h

def endpointClassLift
    (J : TraceJudgment) (T : Trace) {α : Sort _}
    (f : Endpoint → α)
    (hf : ∀ {a b : Endpoint}, J.same T a b → f a = f b) :
    EndpointClass J T → α :=
  Quot.lift f (by
    intro a b h
    exact hf h)

@[simp] theorem endpointClassLift_mk
    (J : TraceJudgment) (T : Trace) {α : Sort _}
    (f : Endpoint → α)
    (hf : ∀ {a b : Endpoint}, J.same T a b → f a = f b)
    (a : Endpoint) :
    endpointClassLift J T f hf (endpointClassOf J T a) = f a := by
  rfl

end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
