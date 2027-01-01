import Mathlib

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace CompletionConservativity

structure Completion (N D Cert : Type*) where
  display : N → D
  certifies : Cert → D → Prop

def CertificateCovered {N D Cert : Type*} (C : Completion N D Cert) (P : D → Prop) : Prop :=
  ∀ d : D, P d → ∃ c : Cert, C.certifies c d

def ConservativeFor {N D Cert : Type*} (C : Completion N D Cert) (P : D → Prop) : Prop :=
  CertificateCovered C P

def ArtifactFor {N D Cert : Type*} (C : Completion N D Cert) (P : D → Prop) : Prop :=
  ∃ d : D, P d ∧ ¬ ∃ c : Cert, C.certifies c d

theorem conservative_iff_no_artifact {N D Cert : Type*} (C : Completion N D Cert) (P : D → Prop) :
    ConservativeFor C P ↔ ¬ ArtifactFor C P := by
  unfold ConservativeFor CertificateCovered ArtifactFor
  constructor
  · intro h hc
    rcases hc with ⟨d, hP, hno⟩
    exact hno (h d hP)
  · intro h d hP
    by_contra hno
    exact h ⟨d, hP, hno⟩

def identityCompletion (N : Type*) : Completion N N N where
  display := id
  certifies := fun c d => c = d

theorem identity_conservative (N : Type*) (P : N → Prop) :
    ConservativeFor (identityCompletion N) P := by
  intro d _
  exact ⟨d, rfl⟩

def productCompletion {N₁ D₁ Cert₁ N₂ D₂ Cert₂ : Type*}
    (C₁ : Completion N₁ D₁ Cert₁) (C₂ : Completion N₂ D₂ Cert₂) :
    Completion (N₁ × N₂) (D₁ × D₂) (Cert₁ × Cert₂) where
  display := fun n => (C₁.display n.1, C₂.display n.2)
  certifies := fun c d => C₁.certifies c.1 d.1 ∧ C₂.certifies c.2 d.2

def ProductPredicate {D₁ D₂ : Type*} (P₁ : D₁ → Prop) (P₂ : D₂ → Prop) : D₁ × D₂ → Prop :=
  fun d => P₁ d.1 ∧ P₂ d.2

theorem product_conservative
    {N₁ D₁ Cert₁ N₂ D₂ Cert₂ : Type*}
    (C₁ : Completion N₁ D₁ Cert₁) (C₂ : Completion N₂ D₂ Cert₂)
    (P₁ : D₁ → Prop) (P₂ : D₂ → Prop)
    (h₁ : ConservativeFor C₁ P₁) (h₂ : ConservativeFor C₂ P₂) :
    ConservativeFor (productCompletion C₁ C₂) (ProductPredicate P₁ P₂) := by
  intro d hd
  rcases hd with ⟨hP₁, hP₂⟩
  rcases h₁ d.1 hP₁ with ⟨c₁, hc₁⟩
  rcases h₂ d.2 hP₂ with ⟨c₂, hc₂⟩
  exact ⟨(c₁, c₂), ⟨hc₁, hc₂⟩⟩

theorem completion_conservativity_headline (N D Cert : Type*) (C : Completion N D Cert) :
    (∀ P : D → Prop, ConservativeFor C P ↔ ¬ ArtifactFor C P)
      ∧ (∀ P : N → Prop, ConservativeFor (identityCompletion N) P) :=
  ⟨fun P => conservative_iff_no_artifact C P, identity_conservative N⟩

theorem product_completion_headline
    {N₁ D₁ Cert₁ N₂ D₂ Cert₂ : Type*}
    (C₁ : Completion N₁ D₁ Cert₁) (C₂ : Completion N₂ D₂ Cert₂)
    (P₁ : D₁ → Prop) (P₂ : D₂ → Prop) :
    ConservativeFor C₁ P₁ → ConservativeFor C₂ P₂ →
      ConservativeFor (productCompletion C₁ C₂) (ProductPredicate P₁ P₂) :=
  product_conservative C₁ C₂ P₁ P₂

def functionCompletion (I N D Cert : Type*) (C : Completion N D Cert) :
    Completion (I → N) (I → D) (I → Cert) where
  display := fun n i => C.display (n i)
  certifies := fun c d => ∀ i : I, C.certifies (c i) (d i)

def AllPredicate {I D : Type*} (P : D → Prop) : (I → D) → Prop :=
  fun d => ∀ i : I, P (d i)

theorem function_conservative
    {I N D Cert : Type*} (C : Completion N D Cert) (P : D → Prop)
    (hC : ConservativeFor C P) :
    ConservativeFor (functionCompletion I N D Cert C) (AllPredicate P) := by
  intro d hd
  choose c hc using fun i : I => hC (d i) (hd i)
  exact ⟨c, hc⟩

theorem function_completion_headline
    {I N D Cert : Type*} (C : Completion N D Cert) (P : D → Prop) :
    ConservativeFor C P →
      ConservativeFor (functionCompletion I N D Cert C) (AllPredicate P) :=
  function_conservative C P

end CompletionConservativity
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
