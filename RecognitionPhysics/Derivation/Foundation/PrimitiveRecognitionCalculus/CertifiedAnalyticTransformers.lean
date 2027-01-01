import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.CertifiedAnalyticProtocols

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace CertifiedAnalyticTransformers

open DeltaReal

structure RichRegistry where
  const : ℕ → Protocol
  unary : ℕ → Protocol → Protocol
  binary : ℕ → Protocol → Protocol → Protocol

inductive RichExpr where
  | rat : ℚ → RichExpr
  | const : ℕ → RichExpr
  | neg : RichExpr → RichExpr
  | add : RichExpr → RichExpr → RichExpr
  | sub : RichExpr → RichExpr → RichExpr
  | unary : ℕ → RichExpr → RichExpr
  | binary : ℕ → RichExpr → RichExpr → RichExpr
  deriving DecidableEq, Repr, Countable

namespace RichExpr

noncomputable def eval (R : RichRegistry) : RichExpr → Protocol
  | .rat q => Protocol.ofRat q
  | .const k => R.const k
  | .neg a => Protocol.neg (eval R a)
  | .add a b => Protocol.add (eval R a) (eval R b)
  | .sub a b => Protocol.sub (eval R a) (eval R b)
  | .unary k a => R.unary k (eval R a)
  | .binary k a b => R.binary k (eval R a) (eval R b)

noncomputable def value (R : RichRegistry) (e : RichExpr) : ℝ :=
  (eval R e).value

noncomputable def values (R : RichRegistry) : Set ℝ := Set.range (value R)

theorem values_countable (R : RichRegistry) : (values R).Countable :=
  Set.countable_range (value R)

theorem every_value_has_protocol (R : RichRegistry) (x : ℝ) (hx : x ∈ values R) :
    ∃ p : Protocol, p.value = x := by
  rcases hx with ⟨e, rfl⟩
  exact ⟨eval R e, rfl⟩

@[simp] theorem value_rat (R : RichRegistry) (q : ℚ) :
    value R (.rat q) = (q : ℝ) := by
  simp [value, eval, Protocol.value_ofRat]

theorem value_add (R : RichRegistry) (a b : RichExpr) :
    value R (.add a b) = value R a + value R b := by
  simp [value, eval, Protocol.value_add]

theorem value_neg (R : RichRegistry) (a : RichExpr) :
    value R (.neg a) = - value R a := by
  simp [value, eval, Protocol.value_neg]

theorem value_sub (R : RichRegistry) (a b : RichExpr) :
    value R (.sub a b) = value R a - value R b := by
  simp [value, eval, Protocol.value_sub]

theorem rich_transformer_closure (R : RichRegistry) :
    (values R).Countable
      ∧ (∀ x : ℝ, x ∈ values R → ∃ p : Protocol, p.value = x)
      ∧ (∀ q : ℚ, value R (.rat q) = (q : ℝ))
      ∧ (∀ a b : RichExpr, value R (.add a b) = value R a + value R b)
      ∧ (∀ a : RichExpr, value R (.neg a) = - value R a)
      ∧ (∀ a b : RichExpr, value R (.sub a b) = value R a - value R b) :=
  ⟨values_countable R, every_value_has_protocol R, value_rat R, value_add R,
    value_neg R, value_sub R⟩

end RichExpr

def composeUnary (f g : Protocol → Protocol) : Protocol → Protocol :=
  fun p => f (g p)

theorem composeUnary_assoc (f g h : Protocol → Protocol) :
    composeUnary (composeUnary f g) h = composeUnary f (composeUnary g h) := by
  rfl

def composedUnary (R : RichRegistry) (i j : ℕ) : Protocol → Protocol :=
  composeUnary (R.unary i) (R.unary j)

theorem certified_transformer_headline (R : RichRegistry) :
    (RichExpr.values R).Countable
      ∧ (∀ x : ℝ, x ∈ RichExpr.values R → ∃ p : Protocol, p.value = x)
      ∧ (∀ f g h : Protocol → Protocol,
          composeUnary (composeUnary f g) h = composeUnary f (composeUnary g h)) :=
  ⟨RichExpr.values_countable R, RichExpr.every_value_has_protocol R, composeUnary_assoc⟩

end CertifiedAnalyticTransformers
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
