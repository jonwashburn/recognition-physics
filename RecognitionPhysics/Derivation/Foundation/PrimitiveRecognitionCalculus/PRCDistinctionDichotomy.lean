import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCInevitabilityInstances

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace DistinctionDichotomy

open FormalSystem

def Degenerate (F : FormalSystem) : Prop := ∀ a b : F.Token, ¬ F.distinguishes a b

def Discriminating (F : FormalSystem) : Prop := ∃ a b : F.Token, F.distinguishes a b

def ExprReflexive (F : FormalSystem) : Prop := ∀ e : F.Expr, F.exprExtends e e

def RealizesDelta (F : FormalSystem) : Prop := Nonempty (PRCEmbeddingInto F)

theorem not_degenerate_iff_discriminating (F : FormalSystem) :
    ¬ Degenerate F ↔ Discriminating F := by
  constructor
  · intro h
    by_contra hc
    exact h (fun a b hab => hc ⟨a, b, hab⟩)
  · rintro ⟨a, b, hab⟩ hdeg
    exact hdeg a b hab

theorem realizesDelta_of_discriminating
    (F : FormalSystem) (hdisc : Discriminating F) (hrefl : ExprReflexive F) :
    RealizesDelta F := by
  obtain ⟨a, b, hab⟩ := hdisc
  refine ⟨{
    endpointMap := fun e => match e.side with
      | Side.left => a
      | Side.right => b
    traceMap := fun _ => F.traceExpr Trace.empty
    preserves_distinction := ?_
    preserves_trace_extension := ?_ }⟩
  · show F.distinguishes a b
    exact hab
  · intro _ _ _
    exact hrefl _

theorem not_degenerate_of_realizesDelta (F : FormalSystem) (h : RealizesDelta F) :
    ¬ Degenerate F := by
  obtain ⟨emb⟩ := h
  intro hdeg
  exact hdeg _ _ emb.preserves_distinction

theorem distinction_dichotomy (F : FormalSystem) (hrefl : ExprReflexive F) :
    Degenerate F ∨ RealizesDelta F := by
  by_cases h : Discriminating F
  · exact Or.inr (realizesDelta_of_discriminating F h hrefl)
  · exact Or.inl (fun a b hab => h ⟨a, b, hab⟩)

theorem distinction_not_optional (F : FormalSystem) (hrefl : ExprReflexive F) :
    (RealizesDelta F ↔ Discriminating F)
      ∧ (Degenerate F ∨ RealizesDelta F)
      ∧ (RealizesDelta F → ¬ Degenerate F) := by
  refine ⟨⟨?_, ?_⟩, distinction_dichotomy F hrefl, not_degenerate_of_realizesDelta F⟩
  · intro h
    exact (not_degenerate_iff_discriminating F).mp (not_degenerate_of_realizesDelta F h)
  · intro h
    exact realizesDelta_of_discriminating F h hrefl

theorem prcFormalSystem_exprReflexive : ExprReflexive PRCFormalSystem :=
  fun T => Trace.extends_refl T

theorem ofTwoDistinct_exprReflexive {α : Type} (a₀ a₁ : α) (hne : a₀ ≠ a₁) :
    ExprReflexive (InevitabilityInstances.ofTwoDistinct a₀ a₁ hne) :=
  fun n => Nat.le_refl n

theorem named_foundations_not_degenerate :
    ¬ Degenerate InevitabilityInstances.boolLogicSystem
      ∧ ¬ Degenerate InevitabilityInstances.peanoSystem
      ∧ ¬ Degenerate InevitabilityInstances.setFoundationSystem
      ∧ ¬ Degenerate InevitabilityInstances.typeTheorySystem :=
  ⟨not_degenerate_of_realizesDelta _ InevitabilityInstances.boolLogicSystem_embeds_delta,
    not_degenerate_of_realizesDelta _ InevitabilityInstances.peanoSystem_embeds_delta,
    not_degenerate_of_realizesDelta _ InevitabilityInstances.setFoundationSystem_embeds_delta,
    not_degenerate_of_realizesDelta _ InevitabilityInstances.typeTheorySystem_embeds_delta⟩

end DistinctionDichotomy
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
