import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.TraceLogic

/-!
# The two endpoints of a formal system

Here expressivity asks for a specific pair of expressions. The
embedding sends the two endpoints to such expressions and uses the
stated relation on the system.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus

structure FormalSystem where
  Token : Type
  Expr : Type
  distinguishes : Token → Token → Prop
  exprExtends : Expr → Expr → Prop
  endpointToken : Endpoint → Token
  traceExpr : Trace → Expr
  traceExpr_extends :
    ∀ {T U : Trace}, Trace.Extends T U → exprExtends (traceExpr T) (traceExpr U)

namespace FormalSystem

def Expressive (F : FormalSystem) : Prop :=
  F.distinguishes (F.endpointToken Endpoint.left) (F.endpointToken Endpoint.right)

end FormalSystem

structure PRCEmbeddingInto (F : FormalSystem) where
  endpointMap : Endpoint → F.Token
  traceMap : Trace → F.Expr
  preserves_distinction :
    F.distinguishes (endpointMap Endpoint.left) (endpointMap Endpoint.right)
  preserves_trace_extension :
    ∀ {T U : Trace}, Trace.Extends T U → F.exprExtends (traceMap T) (traceMap U)

def PRCEmbeddingInto.ofExpressive
    (F : FormalSystem) (hF : F.Expressive) : PRCEmbeddingInto F where
  endpointMap := F.endpointToken
  traceMap := F.traceExpr
  preserves_distinction := hF
  preserves_trace_extension := F.traceExpr_extends

def FormalSystemEmbeddingTarget : Prop :=
  ∀ F : FormalSystem, F.Expressive → Nonempty (PRCEmbeddingInto F)

theorem FormalSystemEmbeddingTarget_proved :
    FormalSystemEmbeddingTarget := by
  intro F hF
  exact ⟨PRCEmbeddingInto.ofExpressive F hF⟩

theorem Endpoint.left_ne_right :
    Endpoint.left ≠ Endpoint.right := by
  intro h
  have hside := congrArg Endpoint.side h
  cases hside

def PRCFormalSystem : FormalSystem where
  Token := Endpoint
  Expr := Trace
  distinguishes := fun a b => a ≠ b
  exprExtends := Trace.Extends
  endpointToken := id
  traceExpr := id
  traceExpr_extends := by
    intro T U hTU
    exact hTU

theorem PRCFormalSystem_expressive :
    PRCFormalSystem.Expressive := by
  exact Endpoint.left_ne_right

theorem PRCFormalSystem_embedding :
    Nonempty (PRCEmbeddingInto PRCFormalSystem) :=
  FormalSystemEmbeddingTarget_proved PRCFormalSystem PRCFormalSystem_expressive

structure FormalSystemCertificate : Prop where
  formal_system_surface : Nonempty FormalSystem
  prc_system_expressive : PRCFormalSystem.Expressive
  prc_system_embedding : Nonempty (PRCEmbeddingInto PRCFormalSystem)
  embedding_target : FormalSystemEmbeddingTarget
  embedding_from_expressive :
    ∀ F : FormalSystem, F.Expressive → Nonempty (PRCEmbeddingInto F)
  strength_tag : StrengthTag.deltaOnly = StrengthTag.deltaOnly

theorem formal_system_certificate : FormalSystemCertificate where
  formal_system_surface := ⟨PRCFormalSystem⟩
  prc_system_expressive := PRCFormalSystem_expressive
  prc_system_embedding := PRCFormalSystem_embedding
  embedding_target := FormalSystemEmbeddingTarget_proved
  embedding_from_expressive := FormalSystemEmbeddingTarget_proved
  strength_tag := rfl

end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
