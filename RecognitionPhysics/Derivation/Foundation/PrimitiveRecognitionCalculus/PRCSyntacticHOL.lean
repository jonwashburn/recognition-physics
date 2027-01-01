import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCDistinctionDichotomy

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace SyntacticHOL

open FormalSystem

inductive HOLTerm : Type where

  | trueC : HOLTerm

  | falseC : HOLTerm

  | not : HOLTerm → HOLTerm

  | imp : HOLTerm → HOLTerm → HOLTerm

  | eq : HOLTerm → HOLTerm → HOLTerm
  deriving DecidableEq, Repr

inductive HOLDeriv : List HOLTerm → HOLTerm → Type where

  | truth {Γ : List HOLTerm} : HOLDeriv Γ HOLTerm.trueC

  | assum {Γ : List HOLTerm} {t : HOLTerm} (h : t ∈ Γ) : HOLDeriv Γ t

  | refl {Γ : List HOLTerm} (t : HOLTerm) : HOLDeriv Γ (HOLTerm.eq t t)

  | eq_mp {Γ : List HOLTerm} {a b : HOLTerm}
      (dab : HOLDeriv Γ (HOLTerm.eq a b)) (da : HOLDeriv Γ a) : HOLDeriv Γ b

  | mp {Γ : List HOLTerm} {a b : HOLTerm}
      (dab : HOLDeriv Γ (HOLTerm.imp a b)) (da : HOLDeriv Γ a) : HOLDeriv Γ b

  | disch {Γ : List HOLTerm} {b : HOLTerm} (a : HOLTerm)
      (d : HOLDeriv (a :: Γ) b) : HOLDeriv Γ (HOLTerm.imp a b)

  | not_intro {Γ : List HOLTerm} {a : HOLTerm}
      (d : HOLDeriv Γ (HOLTerm.imp a HOLTerm.falseC)) : HOLDeriv Γ (HOLTerm.not a)

  | not_elim {Γ : List HOLTerm} {a : HOLTerm}
      (d : HOLDeriv Γ (HOLTerm.not a)) : HOLDeriv Γ (HOLTerm.imp a HOLTerm.falseC)

abbrev HOLThm (t : HOLTerm) : Type := HOLDeriv [] t

def deriv_T_ne_F : HOLThm (HOLTerm.not (HOLTerm.eq HOLTerm.trueC HOLTerm.falseC)) :=
  HOLDeriv.not_intro
    (HOLDeriv.disch (HOLTerm.eq HOLTerm.trueC HOLTerm.falseC)
      (HOLDeriv.eq_mp
        (HOLDeriv.assum (List.Mem.head _))
        HOLDeriv.truth))

def HOLTerm.denote : HOLTerm → Prop
  | HOLTerm.trueC => True
  | HOLTerm.falseC => False
  | HOLTerm.not t => ¬ t.denote
  | HOLTerm.imp a b => a.denote → b.denote
  | HOLTerm.eq a b => a.denote ↔ b.denote

def CtxDenote (Γ : List HOLTerm) : Prop := ∀ t, t ∈ Γ → t.denote

theorem holderiv_sound : ∀ {Γ : List HOLTerm} {t : HOLTerm},
    HOLDeriv Γ t → CtxDenote Γ → t.denote
  | _, _, HOLDeriv.truth, _ => True.intro
  | _, _, HOLDeriv.assum h, hΓ => hΓ _ h
  | _, _, HOLDeriv.refl _, _ => Iff.rfl
  | _, _, HOLDeriv.eq_mp dab da, hΓ =>
      (holderiv_sound dab hΓ).mp (holderiv_sound da hΓ)
  | _, _, HOLDeriv.mp dab da, hΓ =>
      (holderiv_sound dab hΓ) (holderiv_sound da hΓ)
  | _, _, HOLDeriv.disch a d, hΓ => fun ha =>
      holderiv_sound d (fun u hu => by
        cases hu with
        | head => exact ha
        | tail _ hu' => exact hΓ u hu')
  | _, _, HOLDeriv.not_intro d, hΓ => fun ha => holderiv_sound d hΓ ha
  | _, _, HOLDeriv.not_elim d, hΓ => fun ha => holderiv_sound d hΓ ha

theorem holthm_sound {t : HOLTerm} (d : HOLThm t) : t.denote :=
  holderiv_sound d (fun _ hu => nomatch hu)

theorem model_separates : ¬ (True ↔ False) :=
  fun h => h.mp True.intro

theorem holderiv_no_eq
    (d : HOLThm (HOLTerm.eq HOLTerm.trueC HOLTerm.falseC)) : False :=
  model_separates (holthm_sound d)

theorem holderiv_consistent (d : HOLThm HOLTerm.falseC) : False :=
  holthm_sound d

def holSystem : FormalSystem where
  Token := HOLTerm
  Expr := ℕ
  distinguishes := fun a b => Nonempty (HOLThm (HOLTerm.not (HOLTerm.eq a b)))
  exprExtends := fun m n => m ≤ n
  endpointToken := fun e =>
    match e.side with
    | Side.left => HOLTerm.trueC
    | Side.right => HOLTerm.falseC
  traceExpr := Trace.length
  traceExpr_extends := fun h => InevitabilityInstances.length_le_of_extends h

theorem holSystem_expressive : holSystem.Expressive :=
  ⟨deriv_T_ne_F⟩

theorem holSystem_embeds_delta : Nonempty (PRCEmbeddingInto holSystem) :=
  FormalSystemEmbeddingTarget_proved holSystem holSystem_expressive

theorem holSystem_exprReflexive : DistinctionDichotomy.ExprReflexive holSystem :=
  fun n => Nat.le_refl n

theorem holSystem_not_degenerate : ¬ DistinctionDichotomy.Degenerate holSystem :=
  DistinctionDichotomy.not_degenerate_of_realizesDelta holSystem holSystem_embeds_delta

theorem holSystem_not_total :
    ¬ holSystem.distinguishes HOLTerm.trueC HOLTerm.trueC := by
  rintro ⟨d⟩
  exact (holthm_sound d) Iff.rfl

theorem syntactic_hol_realizes_delta :
    (∀ (Γ : List HOLTerm) (t : HOLTerm), HOLDeriv Γ t → CtxDenote Γ → t.denote)
      ∧ Nonempty (HOLThm (HOLTerm.not (HOLTerm.eq HOLTerm.trueC HOLTerm.falseC)))
      ∧ (¬ (True ↔ False))
      ∧ (HOLThm (HOLTerm.eq HOLTerm.trueC HOLTerm.falseC) → False)
      ∧ Nonempty (PRCEmbeddingInto holSystem) :=
  ⟨fun _ _ d hΓ => holderiv_sound d hΓ, ⟨deriv_T_ne_F⟩, model_separates,
    holderiv_no_eq, holSystem_embeds_delta⟩

end SyntacticHOL
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
