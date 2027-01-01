import Mathlib.SetTheory.ZFC.Basic
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCDistinctionDichotomy

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace SyntacticZFParse

open FormalSystem

abbrev ZF := ZFSet.{0}

inductive ZFTerm where
  | const_e
  | const_s
  deriving DecidableEq, Repr

inductive ZFFormula where
  | mem : ZFTerm → ZFTerm → ZFFormula
  | eq : ZFTerm → ZFTerm → ZFFormula
  | neg : ZFFormula → ZFFormula
  deriving DecidableEq, Repr

inductive ZFDeriv : List ZFFormula → ZFFormula → Type where

  | hyp {Γ : List ZFFormula} {φ : ZFFormula} :
      φ ∈ Γ → ZFDeriv Γ φ

  | ax_empty {Γ : List ZFFormula} (z : ZFTerm) :
      ZFDeriv Γ (.neg (.mem z .const_e))

  | ax_singleton_mp {Γ : List ZFFormula} {z : ZFTerm} :
      ZFDeriv Γ (.mem z .const_s) → ZFDeriv Γ (.eq z .const_e)

  | ax_singleton_mpr {Γ : List ZFFormula} {z : ZFTerm} :
      ZFDeriv Γ (.eq z .const_e) → ZFDeriv Γ (.mem z .const_s)

  | eq_refl {Γ : List ZFFormula} (t : ZFTerm) :
      ZFDeriv Γ (.eq t t)

  | eq_symm {Γ : List ZFFormula} {a b : ZFTerm} :
      ZFDeriv Γ (.eq a b) → ZFDeriv Γ (.eq b a)

  | eq_subst {Γ : List ZFFormula} {a b c : ZFTerm} :
      ZFDeriv Γ (.eq a b) → ZFDeriv Γ (.mem c a) → ZFDeriv Γ (.mem c b)

  | neg_intro {Γ : List ZFFormula} {φ ψ : ZFFormula} :
      ZFDeriv (φ :: Γ) ψ → ZFDeriv (φ :: Γ) (.neg ψ) → ZFDeriv Γ (.neg φ)

def deriv_e_ne_s : ZFDeriv [] (.neg (.eq .const_e .const_s)) :=
  .neg_intro
    (.eq_subst
      (.eq_symm (.hyp (List.Mem.head _)))
      (.ax_singleton_mpr (.eq_refl .const_e)))
    (.ax_empty .const_e)

noncomputable def ZFTerm.interp : ZFTerm → ZF
  | .const_e => ∅
  | .const_s => {∅}

def ZFFormula.holds : ZFFormula → Prop
  | .mem a b => a.interp ∈ b.interp
  | .eq a b => a.interp = b.interp
  | .neg φ => ¬ φ.holds

theorem zfderiv_sound :
    ∀ {Γ : List ZFFormula} {φ : ZFFormula},
      ZFDeriv Γ φ → (∀ χ ∈ Γ, χ.holds) → φ.holds := by
  intro Γ φ d
  induction d with
  | hyp h =>
      intro hΓ
      exact hΓ _ h
  | ax_empty z =>
      intro _
      simp only [ZFFormula.holds, ZFTerm.interp]
      exact ZFSet.notMem_empty _
  | ax_singleton_mp _ ih =>
      intro hΓ
      have h := ih hΓ
      simp only [ZFFormula.holds, ZFTerm.interp] at h ⊢
      exact ZFSet.mem_singleton.mp h
  | ax_singleton_mpr _ ih =>
      intro hΓ
      have h := ih hΓ
      simp only [ZFFormula.holds, ZFTerm.interp] at h ⊢
      exact ZFSet.mem_singleton.mpr h
  | eq_refl t =>
      intro _
      simp only [ZFFormula.holds]
  | eq_symm _ ih =>
      intro hΓ
      have h := ih hΓ
      simp only [ZFFormula.holds] at h ⊢
      exact h.symm
  | eq_subst _ _ ih₁ ih₂ =>
      intro hΓ
      have h₁ := ih₁ hΓ
      have h₂ := ih₂ hΓ
      simp only [ZFFormula.holds] at h₁ h₂ ⊢
      exact h₁ ▸ h₂
  | @neg_intro Γ' φ' ψ' _ _ ih₁ ih₂ =>
      intro hΓ
      simp only [ZFFormula.holds]
      intro hφ
      have hΓ' : ∀ χ ∈ φ' :: Γ', χ.holds := by
        intro χ hχ
        cases hχ with
        | head => exact hφ
        | tail _ h => exact hΓ χ h
      have hψ := ih₁ hΓ'
      have hnψ := ih₂ hΓ'
      simp only [ZFFormula.holds] at hnψ
      exact hnψ hψ

theorem zfderiv_sound_closed {φ : ZFFormula} (d : ZFDeriv [] φ) : φ.holds :=
  zfderiv_sound d (fun _ h => nomatch h)

theorem model_separates : (∅ : ZF) ≠ ({∅} : ZF) := by
  intro h
  have h1 : (∅ : ZF) ∈ ({∅} : ZF) := ZFSet.mem_singleton.mpr rfl
  rw [← h] at h1
  exact ZFSet.notMem_empty ∅ h1

theorem zfderiv_no_eq (d : ZFDeriv [] (.eq .const_e .const_s)) : False := by
  have h := zfderiv_sound_closed d
  simp only [ZFFormula.holds, ZFTerm.interp] at h
  exact model_separates h

def zfSyntacticSystem : FormalSystem where
  Token := ZFTerm
  Expr := ℕ
  distinguishes := fun a b => Nonempty (ZFDeriv [] (.neg (.eq a b)))
  exprExtends := fun m n => m ≤ n
  endpointToken := fun e =>
    match e.side with
    | Side.left => ZFTerm.const_e
    | Side.right => ZFTerm.const_s
  traceExpr := Trace.length
  traceExpr_extends := fun h => InevitabilityInstances.length_le_of_extends h

theorem zfSyntacticSystem_expressive : zfSyntacticSystem.Expressive := by
  show Nonempty (ZFDeriv [] (.neg (.eq .const_e .const_s)))
  exact ⟨deriv_e_ne_s⟩

theorem zfSyntacticSystem_embeds_delta :
    Nonempty (PRCEmbeddingInto zfSyntacticSystem) :=
  FormalSystemEmbeddingTarget_proved zfSyntacticSystem zfSyntacticSystem_expressive

theorem zfSyntacticSystem_exprReflexive :
    DistinctionDichotomy.ExprReflexive zfSyntacticSystem :=
  fun n => Nat.le_refl n

theorem zfSyntacticSystem_not_degenerate :
    ¬ DistinctionDichotomy.Degenerate zfSyntacticSystem :=
  DistinctionDichotomy.not_degenerate_of_realizesDelta zfSyntacticSystem
    zfSyntacticSystem_embeds_delta

theorem syntactic_zf_realizes_delta :
    (∀ φ : ZFFormula, ZFDeriv [] φ → φ.holds)
      ∧ Nonempty (ZFDeriv [] (.neg (.eq .const_e .const_s)))
      ∧ ((∅ : ZF) ≠ ({∅} : ZF))
      ∧ (ZFDeriv [] (.eq .const_e .const_s) → False)
      ∧ Nonempty (PRCEmbeddingInto zfSyntacticSystem) :=
  ⟨fun _ d => zfderiv_sound_closed d, ⟨deriv_e_ne_s⟩, model_separates,
    zfderiv_no_eq, zfSyntacticSystem_embeds_delta⟩

end SyntacticZFParse
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
