import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Basic

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus

structure TraceJudgment where

  same : Trace → Endpoint → Endpoint → Prop

  diff : Trace → Endpoint → Endpoint → Prop

  same_refl_proof : ∀ T : Trace, Reflexive (same T)

  same_symm_proof : ∀ T : Trace, Symmetric (same T)

  same_trans_proof : ∀ T : Trace, Transitive (same T)

  same_diff_exclusive :
    ∀ {T : Trace} {a b : Endpoint}, same T a b → diff T a b → False

namespace TraceJudgment

theorem same_refl (J : TraceJudgment) (T : Trace) (a : Endpoint) :
    J.same T a a :=
  J.same_refl_proof T a

theorem same_symm (J : TraceJudgment) (T : Trace) {a b : Endpoint}
    (h : J.same T a b) :
    J.same T b a :=
  J.same_symm_proof T h

theorem same_trans (J : TraceJudgment) (T : Trace) {a b c : Endpoint}
    (hab : J.same T a b) (hbc : J.same T b c) :
    J.same T a c :=
  J.same_trans_proof T hab hbc

end TraceJudgment

def Consistent (J : TraceJudgment) (T : Trace) : Prop :=
  ∀ a b : Endpoint, ¬ (J.same T a b ∧ J.diff T a b)

theorem consistent_of_exclusive (J : TraceJudgment) (T : Trace) :
    Consistent J T := by
  intro a b h
  exact J.same_diff_exclusive h.1 h.2

def RespectsSame (J : TraceJudgment) (T : Trace)
    (P : Endpoint → Prop) : Prop :=
  ∀ {a b : Endpoint}, J.same T a b → P a → P b

theorem substitute
    (J : TraceJudgment) (T : Trace) (P : Endpoint → Prop)
    (hP : RespectsSame J T P) {a b : Endpoint}
    (hsame : J.same T a b) (ha : P a) :
    P b :=
  hP hsame ha

def verifierEqualityJudgment : TraceJudgment where
  same := fun _ a b => a = b
  diff := fun _ a b => a ≠ b
  same_refl_proof := by
    intro T a
    rfl
  same_symm_proof := by
    intro T a b h
    exact h.symm
  same_trans_proof := by
    intro T a b c hab hbc
    exact hab.trans hbc
  same_diff_exclusive := by
    intro T a b hsame hdiff
    exact hdiff hsame

end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
