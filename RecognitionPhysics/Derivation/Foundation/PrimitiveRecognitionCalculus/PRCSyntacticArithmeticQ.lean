import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCDistinctionDichotomy

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace SyntacticArithmeticQ

open FormalSystem

inductive QTerm : Type where
  | zero : QTerm
  | succ : QTerm → QTerm
deriving Repr, DecidableEq

inductive QFormula : Type where
  | eq : QTerm → QTerm → QFormula
  | neg : QFormula → QFormula
deriving Repr, DecidableEq

inductive QDeriv : QFormula → Type where

  | ax_succ_ne_zero (t : QTerm) : QDeriv (.neg (.eq (.succ t) .zero))

  | ax_succ_inj {s t : QTerm} : QDeriv (.eq (.succ s) (.succ t)) → QDeriv (.eq s t)

  | eq_refl (t : QTerm) : QDeriv (.eq t t)

  | eq_symm {s t : QTerm} : QDeriv (.eq s t) → QDeriv (.eq t s)

  | eq_trans {s t u : QTerm} :
      QDeriv (.eq s t) → QDeriv (.eq t u) → QDeriv (.eq s u)

  | eq_congr_succ {s t : QTerm} : QDeriv (.eq s t) → QDeriv (.eq (.succ s) (.succ t))

  | neg_symm {s t : QTerm} : QDeriv (.neg (.eq s t)) → QDeriv (.neg (.eq t s))

def deriv_one_ne_zero : QDeriv (.neg (.eq (.succ .zero) .zero)) :=
  QDeriv.ax_succ_ne_zero .zero

def deriv_zero_ne_one : QDeriv (.neg (.eq .zero (.succ .zero))) :=
  QDeriv.neg_symm deriv_one_ne_zero

def QTerm.eval : QTerm → ℕ
  | .zero => 0
  | .succ t => Nat.succ t.eval

def QFormula.holds : QFormula → Prop
  | .eq s t => s.eval = t.eval
  | .neg φ => ¬ φ.holds

theorem qderiv_sound : ∀ {φ : QFormula}, QDeriv φ → φ.holds
  | _, .ax_succ_ne_zero t => Nat.succ_ne_zero t.eval
  | _, .ax_succ_inj d => Nat.succ.inj (qderiv_sound d)
  | _, .eq_refl _ => rfl
  | _, .eq_symm d => (qderiv_sound d).symm
  | _, .eq_trans d₁ d₂ => (qderiv_sound d₁).trans (qderiv_sound d₂)
  | _, .eq_congr_succ d => congrArg Nat.succ (qderiv_sound d)
  | _, .neg_symm d => fun h => qderiv_sound d h.symm

theorem model_separates : (1 : ℕ) ≠ 0 :=
  fun h => qderiv_sound deriv_one_ne_zero h

theorem qderiv_no_eq_one_zero : QDeriv (.eq (.succ .zero) .zero) → False :=
  fun d => Nat.succ_ne_zero 0 (qderiv_sound d)

def qSyntacticSystem : FormalSystem where
  Token := QTerm
  Expr := ℕ
  distinguishes := fun a b => Nonempty (QDeriv (.neg (.eq a b)))
  exprExtends := fun m n => m ≤ n
  endpointToken := fun e =>
    match e.side with
    | Side.left => QTerm.zero
    | Side.right => QTerm.succ QTerm.zero
  traceExpr := Trace.length
  traceExpr_extends := fun h => InevitabilityInstances.length_le_of_extends h

theorem qSyntacticSystem_expressive : qSyntacticSystem.Expressive :=
  ⟨deriv_zero_ne_one⟩

theorem qSyntacticSystem_embeds_delta : Nonempty (PRCEmbeddingInto qSyntacticSystem) :=
  FormalSystemEmbeddingTarget_proved qSyntacticSystem qSyntacticSystem_expressive

theorem qSyntacticSystem_exprReflexive :
    DistinctionDichotomy.ExprReflexive qSyntacticSystem :=
  fun n => Nat.le_refl n

theorem qSyntacticSystem_not_degenerate :
    ¬ DistinctionDichotomy.Degenerate qSyntacticSystem :=
  DistinctionDichotomy.not_degenerate_of_realizesDelta
    qSyntacticSystem qSyntacticSystem_embeds_delta

theorem syntactic_q_realizes_delta :
    (∀ φ : QFormula, QDeriv φ → φ.holds)
      ∧ Nonempty (QDeriv (.neg (.eq (.succ .zero) .zero)))
      ∧ ((1 : ℕ) ≠ 0)
      ∧ (QDeriv (.eq (.succ .zero) .zero) → False)
      ∧ Nonempty (PRCEmbeddingInto qSyntacticSystem) :=
  ⟨fun _ d => qderiv_sound d, ⟨deriv_one_ne_zero⟩, model_separates,
    qderiv_no_eq_one_zero, qSyntacticSystem_embeds_delta⟩

end SyntacticArithmeticQ
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
