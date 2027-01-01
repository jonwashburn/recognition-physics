import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.FormalSystem

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace InevitabilityInstances

theorem length_le_of_extends {T U : Trace} (h : Trace.Extends T U) :
    Trace.length T ≤ Trace.length U := by
  obtain ⟨V, hV⟩ := h
  have key : ∀ W : Trace, Trace.length T ≤ Trace.length (Trace.append T W) := by
    intro W
    induction W with
    | empty => simp
    | extend W a ih => simpa using Nat.le_succ_of_le ih
  exact hV ▸ key V

def ofTwoDistinct {α : Type} (a₀ a₁ : α) (_hne : a₀ ≠ a₁) : FormalSystem where
  Token := α
  Expr := Nat
  distinguishes := fun x y => x ≠ y
  exprExtends := fun m n => m ≤ n
  endpointToken := fun e => if e.side = Side.left then a₀ else a₁
  traceExpr := Trace.length
  traceExpr_extends := fun h => length_le_of_extends h

theorem ofTwoDistinct_expressive {α : Type} (a₀ a₁ : α) (hne : a₀ ≠ a₁) :
    (ofTwoDistinct a₀ a₁ hne).Expressive := by
  unfold FormalSystem.Expressive ofTwoDistinct
  simp only [Endpoint.left, Endpoint.right]
  exact hne

theorem two_distinct_realizes_delta {α : Type} (a₀ a₁ : α) (hne : a₀ ≠ a₁) :
    Nonempty (PRCEmbeddingInto (ofTwoDistinct a₀ a₁ hne)) :=
  FormalSystemEmbeddingTarget_proved _ (ofTwoDistinct_expressive a₀ a₁ hne)

def boolLogicSystem : FormalSystem := ofTwoDistinct false true (by decide)

theorem boolLogicSystem_expressive : boolLogicSystem.Expressive :=
  ofTwoDistinct_expressive false true (by decide)

theorem boolLogicSystem_embeds_delta :
    Nonempty (PRCEmbeddingInto boolLogicSystem) :=
  FormalSystemEmbeddingTarget_proved boolLogicSystem boolLogicSystem_expressive

def peanoSystem : FormalSystem := ofTwoDistinct (0 : ℕ) 1 (by decide)

theorem peanoSystem_embeds_delta : Nonempty (PRCEmbeddingInto peanoSystem) :=
  two_distinct_realizes_delta (0 : ℕ) 1 (by decide)

def setFoundationSystem : FormalSystem :=
  ofTwoDistinct (∅ : Set Unit) Set.univ Set.empty_ne_univ

theorem setFoundationSystem_embeds_delta :
    Nonempty (PRCEmbeddingInto setFoundationSystem) :=
  two_distinct_realizes_delta (∅ : Set Unit) Set.univ Set.empty_ne_univ

def typeTheorySystem : FormalSystem :=
  ofTwoDistinct (Sum.inl () : Unit ⊕ Unit) (Sum.inr ()) (by decide)

theorem typeTheorySystem_embeds_delta :
    Nonempty (PRCEmbeddingInto typeTheorySystem) :=
  two_distinct_realizes_delta (Sum.inl () : Unit ⊕ Unit) (Sum.inr ()) (by decide)

theorem named_foundations_embed_delta :
    Nonempty (PRCEmbeddingInto boolLogicSystem)
      ∧ Nonempty (PRCEmbeddingInto peanoSystem)
      ∧ Nonempty (PRCEmbeddingInto setFoundationSystem)
      ∧ Nonempty (PRCEmbeddingInto typeTheorySystem) :=
  ⟨boolLogicSystem_embeds_delta, peanoSystem_embeds_delta,
    setFoundationSystem_embeds_delta, typeTheorySystem_embeds_delta⟩

end InevitabilityInstances
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
