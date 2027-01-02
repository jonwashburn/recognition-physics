import RecognitionPhysics.Derivation.Economics.OpportunityChange
import RecognitionPhysics.Derivation.Economics.AvailableAction

/-!
# From the present ledger and action to the next ledger

A proposed step can be tested on the current bonds. If the step is
available, the same data determine its log strains and the entire next
ledger. Iteration decides feasibility as a proposition, without requiring
the future states as inputs. The initial ledger is assumed to come from
some physical state.
-/

namespace RecognitionPhysics.Derivation.Economics.PhysicalUpdate

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open RecognitionPhysics.Ethics
open BondConservation Harm Effects
open ResourceTests SixReadings OpportunityLedger OpportunityChange AvailableAction

noncomputable section

variable (c : Standard) {s t : PhysicalState} {a : Action}

def successor (l : BondLedger) (a : Action) (e : Fin 6) : ℝ :=
  l.mult e.val + shift a e / (c.offset e + c.need e)

def instruction (l : BondLedger) (a : Action) : ActionSpec :=
  rewriteAction a.actor.val (fun e : Fin 6 =>
    Real.log (successor c l a e) - Real.log (l.mult e.val))

def advance (l : BondLedger) (a : Action) : BondLedger :=
  applyAction (instruction c l a) l

theorem value (h : PhysicalStep a s t) (e : Fin 6) :
    successor c (book c s) a e = values c t e := by
  have hd : (counts t e : ℝ) = counts s e + shift a e := by
    exact_mod_cast step h e
  change values c s e + _ = _
  rw [formula,formula,hd,← add_div,add_assoc]

theorem generate (h : PhysicalStep a s t) :
    instruction c (book c s) a = move c a s t := by
  unfold instruction move effect
  apply congrArg (rewriteAction a.actor.val)
  funext e
  rw [value c h]
  change Real.log (values c t e) - Real.log (values c s e) = _
  rw [formula,formula]
  rfl

theorem step_eq (h : PhysicalStep a s t) : advance c (book c s) a = book c t := by
  rw [advance,generate c h,transition]

theorem actual {l : BondLedger} :
    (accepts c (book c s) a ∧ advance c (book c s) a = l) ↔
      ∃ t, PhysicalStep a s t ∧ book c t = l := by
  constructor
  · rintro ⟨ha,rfl⟩
    obtain ⟨t,ht⟩ := (accept_iff c).mp ha
    exact ⟨t,ht,(step_eq c ht).symm⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨(accept_iff c).mpr ⟨t,ht⟩,step_eq c ht⟩

def permitted (l : BondLedger) : List Action → Prop
  | [] => True
  | a :: as => accepts c l a ∧ permitted (advance c l a) as

theorem execute {as : List Action} (h : Execution s as t) :
    permitted c (book c s) as ∧ as.foldl (advance c) (book c s) = book c t := by
  induction h with
  | nil => exact ⟨True.intro,rfl⟩
  | cons h _ ih =>
      rw [permitted,List.foldl_cons,step_eq c h]
      exact ⟨⟨(accept_iff c).mpr ⟨_,h⟩,ih.1⟩,ih.2⟩

theorem permitted_iff (as : List Action) :
    permitted c (book c s) as ↔ Feasible s as := by
  constructor
  · induction as generalizing s with
    | nil => exact fun _ => ⟨s,.nil s⟩
    | cons a as ih =>
        rw [permitted]
        rintro ⟨ha,h⟩
        obtain ⟨u,hu⟩ := (accept_iff c).mp ha
        rw [step_eq c hu] at h
        obtain ⟨v,hv⟩ := ih h
        exact ⟨v,.cons hu hv⟩
  · rintro ⟨t,h⟩
    exact (execute c h).1

theorem run_iff (as : List Action) (l : BondLedger) :
    (permitted c (book c s) as ∧ as.foldl (advance c) (book c s) = l) ↔
    ∃ t, Execution s as t ∧ book c t = l := by
  constructor
  · rintro ⟨ha,rfl⟩
    obtain ⟨t,h⟩ := (permitted_iff c as).mp ha
    exact ⟨t,h,(execute c h).2.symm⟩
  · rintro ⟨t,h,rfl⟩
    exact execute c h

end

end RecognitionPhysics.Derivation.Economics.PhysicalUpdate
