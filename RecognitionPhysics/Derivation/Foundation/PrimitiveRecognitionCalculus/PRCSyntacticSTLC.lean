import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCDistinctionDichotomy

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace SyntacticSTLC

open FormalSystem

inductive Ty where
  | bool : Ty
  | arrow : Ty → Ty → Ty

inductive Tm where
  | tt : Tm
  | ff : Tm
  | ite : Tm → Tm → Tm → Tm
  | var : ℕ → Tm
  | lam : Ty → Tm → Tm
  | app : Tm → Tm → Tm

def Tm.shift : ℕ → ℕ → Tm → Tm
  | _, _, Tm.tt => Tm.tt
  | _, _, Tm.ff => Tm.ff
  | d, c, Tm.ite b x y => Tm.ite (Tm.shift d c b) (Tm.shift d c x) (Tm.shift d c y)
  | d, c, Tm.var k => if k < c then Tm.var k else Tm.var (k + d)
  | d, c, Tm.lam A t => Tm.lam A (Tm.shift d (c + 1) t)
  | d, c, Tm.app f a => Tm.app (Tm.shift d c f) (Tm.shift d c a)

def Tm.subst : ℕ → Tm → Tm → Tm
  | _, _, Tm.tt => Tm.tt
  | _, _, Tm.ff => Tm.ff
  | j, s, Tm.ite c x y => Tm.ite (Tm.subst j s c) (Tm.subst j s x) (Tm.subst j s y)
  | j, s, Tm.var k =>
      if k = j then s else if j < k then Tm.var (k - 1) else Tm.var k
  | j, s, Tm.lam A t => Tm.lam A (Tm.subst (j + 1) (Tm.shift 1 0 s) t)
  | j, s, Tm.app f a => Tm.app (Tm.subst j s f) (Tm.subst j s a)

inductive Lookup : List Ty → ℕ → Ty → Prop where
  | zero {Γ : List Ty} {A : Ty} : Lookup (A :: Γ) 0 A
  | succ {Γ : List Ty} {n : ℕ} {A B : Ty} :
      Lookup Γ n A → Lookup (B :: Γ) (n + 1) A

theorem lookup_empty {n : ℕ} {A : Ty} : ¬ Lookup ([] : List Ty) n A := by
  intro h
  cases h

inductive HasType : List Ty → Tm → Ty → Prop where
  | tt {Γ : List Ty} : HasType Γ Tm.tt Ty.bool
  | ff {Γ : List Ty} : HasType Γ Tm.ff Ty.bool
  | ite {Γ : List Ty} {c a b : Tm} {A : Ty} :
      HasType Γ c Ty.bool → HasType Γ a A → HasType Γ b A →
        HasType Γ (Tm.ite c a b) A
  | var {Γ : List Ty} {n : ℕ} {A : Ty} :
      Lookup Γ n A → HasType Γ (Tm.var n) A
  | lam {Γ : List Ty} {A B : Ty} {t : Tm} :
      HasType (A :: Γ) t B → HasType Γ (Tm.lam A t) (Ty.arrow A B)
  | app {Γ : List Ty} {A B : Ty} {f a : Tm} :
      HasType Γ f (Ty.arrow A B) → HasType Γ a A → HasType Γ (Tm.app f a) B

inductive Step : Tm → Tm → Prop where
  | iteTrue {a b : Tm} : Step (Tm.ite Tm.tt a b) a
  | iteFalse {a b : Tm} : Step (Tm.ite Tm.ff a b) b
  | iteCong {c c' a b : Tm} :
      Step c c' → Step (Tm.ite c a b) (Tm.ite c' a b)
  | beta {A : Ty} {t a : Tm} :
      Step (Tm.app (Tm.lam A t) a) (Tm.subst 0 a t)
  | appCong {f f' a : Tm} :
      Step f f' → Step (Tm.app f a) (Tm.app f' a)

theorem tt_no_step {u : Tm} : ¬ Step Tm.tt u := by
  intro h
  cases h

theorem ff_no_step {u : Tm} : ¬ Step Tm.ff u := by
  intro h
  cases h

theorem lam_no_step {A : Ty} {t u : Tm} : ¬ Step (Tm.lam A t) u := by
  intro h
  cases h

theorem step_deterministic {t u : Tm} (h1 : Step t u) :
    ∀ {v : Tm}, Step t v → u = v := by
  induction h1 with
  | iteTrue =>
    intro v h2
    cases h2 with
    | iteTrue => rfl
    | iteCong hc => exact absurd hc tt_no_step
  | iteFalse =>
    intro v h2
    cases h2 with
    | iteFalse => rfl
    | iteCong hc => exact absurd hc ff_no_step
  | iteCong hc ih =>
    intro v h2
    cases h2 with
    | iteTrue => exact absurd hc tt_no_step
    | iteFalse => exact absurd hc ff_no_step
    | iteCong hc' => rw [ih hc']
  | beta =>
    intro v h2
    cases h2 with
    | beta => rfl
    | appCong hf => exact absurd hf lam_no_step
  | appCong hf ih =>
    intro v h2
    cases h2 with
    | beta => exact absurd hf lam_no_step
    | appCong hf' => rw [ih hf']

inductive Steps : Tm → Tm → Prop where
  | refl (t : Tm) : Steps t t
  | head {t u v : Tm} : Step t u → Steps u v → Steps t v

theorem steps_tt_eq {u : Tm} (h : Steps Tm.tt u) : u = Tm.tt := by
  cases h with
  | refl => rfl
  | head h1 _ => exact absurd h1 tt_no_step

theorem steps_ff_eq {u : Tm} (h : Steps Tm.ff u) : u = Tm.ff := by
  cases h with
  | refl => rfl
  | head h1 _ => exact absurd h1 ff_no_step

def Conv (t u : Tm) : Prop := ∃ v : Tm, Steps t v ∧ Steps u v

theorem conv_refl (t : Tm) : Conv t t :=
  ⟨t, Steps.refl t, Steps.refl t⟩

theorem conv_symm {t u : Tm} (h : Conv t u) : Conv u t := by
  obtain ⟨v, h1, h2⟩ := h
  exact ⟨v, h2, h1⟩

theorem conv_of_step {t u : Tm} (h : Step t u) : Conv t u :=
  ⟨u, Steps.head h (Steps.refl u), Steps.refl u⟩

example : Conv (Tm.ite Tm.tt Tm.ff Tm.tt) Tm.ff :=
  conv_of_step Step.iteTrue

example : Conv (Tm.app (Tm.lam Ty.bool (Tm.var 0)) Tm.tt) Tm.tt :=
  conv_of_step Step.beta

theorem tt_ff_not_conv (h : Conv Tm.tt Tm.ff) : False := by
  obtain ⟨v, h1, h2⟩ := h
  have hv1 : v = Tm.tt := steps_tt_eq h1
  have hv2 : v = Tm.ff := steps_ff_eq h2
  rw [hv1] at hv2
  exact Tm.noConfusion hv2

inductive Value : Tm → Prop where
  | tt : Value Tm.tt
  | ff : Value Tm.ff
  | lam (A : Ty) (t : Tm) : Value (Tm.lam A t)

def Normal (t : Tm) : Prop := ∀ u : Tm, ¬ Step t u

theorem canonical_bool {t : Tm} (hv : Value t) (h : HasType [] t Ty.bool) :
    t = Tm.tt ∨ t = Tm.ff := by
  cases hv with
  | tt => exact Or.inl rfl
  | ff => exact Or.inr rfl
  | lam _ _ => cases h

theorem progress_of_ctx {Γ : List Ty} {t : Tm} {A : Ty}
    (h : HasType Γ t A) : Γ = [] → Value t ∨ ∃ u : Tm, Step t u := by
  induction h with
  | tt =>
    intro _
    exact Or.inl Value.tt
  | ff =>
    intro _
    exact Or.inl Value.ff
  | ite hc _ha _hb ihc _iha _ihb =>
    intro hΓ
    rcases ihc hΓ with hv | ⟨c', hs⟩
    · cases hv with
      | tt => exact Or.inr ⟨_, Step.iteTrue⟩
      | ff => exact Or.inr ⟨_, Step.iteFalse⟩
      | lam _ _ => cases hc
    · exact Or.inr ⟨_, Step.iteCong hs⟩
  | var hlk =>
    intro hΓ
    subst hΓ
    exact absurd hlk lookup_empty
  | lam _hbody _ihbody =>
    intro _
    exact Or.inl (Value.lam _ _)
  | app hf _ha ihf _iha =>
    intro hΓ
    rcases ihf hΓ with hv | ⟨f', hs⟩
    · cases hv with
      | tt => cases hf
      | ff => cases hf
      | lam _ _ => exact Or.inr ⟨_, Step.beta⟩
    · exact Or.inr ⟨_, Step.appCong hs⟩

theorem progress {t : Tm} {A : Ty} (h : HasType [] t A) :
    Value t ∨ ∃ u : Tm, Step t u :=
  progress_of_ctx h rfl

theorem canonicity {t : Tm} (h : HasType [] t Ty.bool) (hn : Normal t) :
    t = Tm.tt ∨ t = Tm.ff := by
  rcases progress h with hv | ⟨u, hs⟩
  · exact canonical_bool hv h
  · exact absurd hs (hn u)

def evalNF : Tm → Option Bool
  | Tm.tt => some true
  | Tm.ff => some false
  | Tm.ite _ _ _ => none
  | Tm.var _ => none
  | Tm.lam _ _ => none
  | Tm.app _ _ => none

theorem evalNF_some {t : Tm} {b : Bool} (h : evalNF t = some b) :
    t = Tm.tt ∨ t = Tm.ff := by
  cases t with
  | tt => exact Or.inl rfl
  | ff => exact Or.inr rfl
  | ite c x y =>
    simp only [evalNF, reduceCtorEq] at h
  | var n =>
    simp only [evalNF, reduceCtorEq] at h
  | lam A body =>
    simp only [evalNF, reduceCtorEq] at h
  | app f a =>
    simp only [evalNF, reduceCtorEq] at h

theorem model_separates : evalNF Tm.tt ≠ evalNF Tm.ff := by
  decide

theorem steps_preserve_evalNF {t u : Tm} {b : Bool}
    (h : evalNF t = some b) (hs : Steps t u) : evalNF u = some b := by
  rcases evalNF_some h with ht | ht
  · subst ht
    rw [steps_tt_eq hs]
    exact h
  · subst ht
    rw [steps_ff_eq hs]
    exact h

abbrev BoolToken := { t : Tm // HasType [] t Ty.bool }

def stlcSystem : FormalSystem where
  Token := BoolToken
  Expr := ℕ
  distinguishes := fun a b => Conv a.val b.val → False
  exprExtends := fun m n => m ≤ n
  endpointToken := fun e =>
    match e.side with
    | Side.left => ⟨Tm.tt, HasType.tt⟩
    | Side.right => ⟨Tm.ff, HasType.ff⟩
  traceExpr := Trace.length
  traceExpr_extends := fun h => InevitabilityInstances.length_le_of_extends h

theorem stlcSystem_expressive : stlcSystem.Expressive := by
  show Conv Tm.tt Tm.ff → False
  exact tt_ff_not_conv

theorem stlcSystem_embeds_delta : Nonempty (PRCEmbeddingInto stlcSystem) :=
  FormalSystemEmbeddingTarget_proved stlcSystem stlcSystem_expressive

theorem stlcSystem_exprReflexive : DistinctionDichotomy.ExprReflexive stlcSystem :=
  fun n => Nat.le_refl n

theorem stlcSystem_not_degenerate : ¬ DistinctionDichotomy.Degenerate stlcSystem :=
  DistinctionDichotomy.not_degenerate_of_realizesDelta stlcSystem stlcSystem_embeds_delta

theorem syntactic_stlc_realizes_delta :
    (∀ t u v : Tm, Step t u → Step t v → u = v)
      ∧ (Conv Tm.tt Tm.ff → False)
      ∧ (∀ t : Tm, HasType [] t Ty.bool → Normal t → t = Tm.tt ∨ t = Tm.ff)
      ∧ evalNF Tm.tt ≠ evalNF Tm.ff
      ∧ Nonempty (PRCEmbeddingInto stlcSystem) :=
  ⟨fun _ _ _ h1 h2 => step_deterministic h1 h2, tt_ff_not_conv,
    fun _ h hn => canonicity h hn, model_separates, stlcSystem_embeds_delta⟩

end SyntacticSTLC
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
