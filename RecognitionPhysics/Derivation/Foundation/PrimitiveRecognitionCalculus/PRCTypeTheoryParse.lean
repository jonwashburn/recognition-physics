import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCDistinctionDichotomy

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace TypeTheoryParse

open FormalSystem

abbrev Two := Bool

theorem canonicity (b : Two) : b = false ∨ b = true := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem no_confusion : (false : Two) ≠ true := by decide

def ttSystem : FormalSystem where
  Token := Two
  Expr := ℕ
  distinguishes := fun a b => a ≠ b
  exprExtends := fun m n => m ≤ n
  endpointToken := fun e =>
    match e.side with
    | Side.left => false
    | Side.right => true
  traceExpr := Trace.length
  traceExpr_extends := fun h => InevitabilityInstances.length_le_of_extends h

theorem ttSystem_expressive : ttSystem.Expressive := by
  show (false : Two) ≠ true
  decide

theorem ttSystem_embeds_delta : Nonempty (PRCEmbeddingInto ttSystem) :=
  FormalSystemEmbeddingTarget_proved ttSystem ttSystem_expressive

theorem ttSystem_exprReflexive : DistinctionDichotomy.ExprReflexive ttSystem :=
  fun n => Nat.le_refl n

theorem ttSystem_not_degenerate : ¬ DistinctionDichotomy.Degenerate ttSystem :=
  DistinctionDichotomy.not_degenerate_of_realizesDelta ttSystem ttSystem_embeds_delta

theorem type_theory_realizes_delta :
    (∀ b : Two, b = false ∨ b = true)
      ∧ ((false : Two) ≠ true)
      ∧ Nonempty (PRCEmbeddingInto ttSystem) :=
  ⟨canonicity, no_confusion, ttSystem_embeds_delta⟩

end TypeTheoryParse
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
