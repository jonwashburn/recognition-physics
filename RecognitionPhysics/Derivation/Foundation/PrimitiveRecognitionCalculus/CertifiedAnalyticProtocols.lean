import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.DeltaReal

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace CertifiedAnalyticProtocols

open DeltaReal

structure Registry where
  const : ℕ → Protocol
  unary : ℕ → Protocol → Protocol

inductive Expr where
  | rat : ℚ → Expr
  | const : ℕ → Expr
  | neg : Expr → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | unary : ℕ → Expr → Expr
  deriving DecidableEq, Repr, Countable

namespace Expr

noncomputable def eval (R : Registry) : Expr → Protocol
  | .rat q => Protocol.ofRat q
  | .const k => R.const k
  | .neg a => Protocol.neg (eval R a)
  | .add a b => Protocol.add (eval R a) (eval R b)
  | .sub a b => Protocol.sub (eval R a) (eval R b)
  | .unary k a => R.unary k (eval R a)

noncomputable def value (R : Registry) (e : Expr) : ℝ :=
  (eval R e).value

noncomputable def values (R : Registry) : Set ℝ := Set.range (value R)

theorem values_countable (R : Registry) : (values R).Countable :=
  Set.countable_range (value R)

theorem every_value_has_protocol (R : Registry) (x : ℝ) (hx : x ∈ values R) :
    ∃ p : Protocol, p.value = x := by
  rcases hx with ⟨e, rfl⟩
  exact ⟨eval R e, rfl⟩

@[simp] theorem value_rat (R : Registry) (q : ℚ) :
    value R (.rat q) = (q : ℝ) := by
  simp [value, eval, Protocol.value_ofRat]

theorem value_add (R : Registry) (a b : Expr) :
    value R (.add a b) = value R a + value R b := by
  simp [value, eval, Protocol.value_add]

theorem value_neg (R : Registry) (a : Expr) :
    value R (.neg a) = - value R a := by
  simp [value, eval, Protocol.value_neg]

theorem value_sub (R : Registry) (a b : Expr) :
    value R (.sub a b) = value R a - value R b := by
  simp [value, eval, Protocol.value_sub]

theorem transcendental_protocol_closure (R : Registry) :
    (values R).Countable
      ∧ (∀ x : ℝ, x ∈ values R → ∃ p : Protocol, p.value = x)
      ∧ (∀ q : ℚ, value R (.rat q) = (q : ℝ))
      ∧ (∀ a b : Expr, value R (.add a b) = value R a + value R b)
      ∧ (∀ a : Expr, value R (.neg a) = - value R a)
      ∧ (∀ a b : Expr, value R (.sub a b) = value R a - value R b) :=
  ⟨values_countable R, every_value_has_protocol R, value_rat R, value_add R,
    value_neg R, value_sub R⟩

end Expr
end CertifiedAnalyticProtocols
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
