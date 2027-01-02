import RecognitionPhysics.Derivation.Economics.SixReadings
import RecognitionPhysics.Derivation.Economics.CapacityReading

/-!
# A comparison on the same physical bond ledger

Use one bond for each of the three opportunities at each person. The
common endpoint is an account, not a third participant with supplies.
Each comparison has its own positive offset and its own requirement.
These assumptions specify the calibration and leave its data open.
-/

namespace RecognitionPhysics.Derivation.Economics.OpportunityLedger

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open RecognitionPhysics.Ethics
open BondConservation Effects Harm
open ResourceTests ResourceOrder SharedResource SixReadings ResourceLedger

noncomputable section

def accounts : Chart 3 6 6 where
  src := fun e => person (pair e).1
  dst := fun _ => 2
  src_ne_dst := by
    intro e h
    exact (Nat.ne_of_lt (pair e).1.isLt) (congrArg Fin.val h)
  assetAcct := id
  liabAcct := id
  asset_inj := fun _ _ _ h => h
  liab_inj := fun _ _ _ h => h
  asset_ne_liab := by
    intro e e' h _
    exact (Nat.ne_of_lt (pair e).1.isLt) (congrArg Fin.val h)

structure Standard where
  offset : Fin 6 → ℝ
  pos : ∀ e, 0 < offset e
  need : Fin 6 → ℕ

variable (c : Standard) {s t : PhysicalState}

def profile : Comparison PhysicalState 6 where
  actual := fun s i => c.offset i + counts s i
  required := fun _ i => c.offset i + c.need i
  actual_pos := by intro s i; exact add_pos_of_pos_of_nonneg (c.pos i) (by positivity)
  required_pos := by intro s i; exact add_pos_of_pos_of_nonneg (c.pos i) (by positivity)

def book (s : PhysicalState) : BondLedger :=
  reading accounts (profile c).profile s

def move (a : Action) (s t : PhysicalState) : ActionSpec :=
  effect (profile c).profile (person a.actor) s t

def values (s : PhysicalState) (i : Fin 6) := (book c s).mult i.val

theorem formula (s : PhysicalState) (i : Fin 6) :
    values c s i = (c.offset i + counts s i) / (c.offset i + c.need i) :=
  comparison_multiplier accounts (profile c) s i

theorem entry_le (i : Fin 6) :
    values c s i ≤ values c t i ↔ counts s i ≤ counts t i := by
  have h := c.pos i
  rw [formula,formula,div_le_div_iff_of_pos_right (by positivity),add_le_add_iff_left]
  exact Nat.cast_le

theorem complete : FullComparison (values c) := by
  intro s t
  simp only [ordered,entry_le]

theorem smallest {ι : Type*} [Fintype ι] (g : PhysicalState → ι → ℝ)
    (h : ∀ s t, (∀ e, values c s e ≤ values c t e) ↔ ∀ i, g s i ≤ g t i) :
    6 ≤ Fintype.card ι :=
  lower (f := g) (fun s t => (complete c s t).trans (h s t))

theorem equality : book c s = book c t ↔ ∀ as, Feasible s as ↔ Feasible t as := by
  constructor
  · intro h as
    exact ⟨(complete c s t).mpr (fun i => by simp [values,h]) as,
      (complete c t s).mpr (fun i => by simp [values,h]) as⟩
  · intro h
    have hs := (ordered s t).mp fun as => (h as).mp
    have ht := (ordered t s).mp fun as => (h as).mpr
    have he : (profile c).profile s = (profile c).profile t := by
      funext i
      simp only [Comparison.profile,profile,le_antisymm (hs i) (ht i)]
    unfold book reading
    rw [he]

theorem determines_supply (h : book c s = book c t) (m n : ℕ) :
    Allocation s m n ↔ Allocation t m n := by
  have g := (equality c).mp h
  have e := le_antisymm (monotone (fun as => (g as).mp)) (monotone (fun as => (g as).mpr))
  rw [Attainable.exactly,Attainable.exactly,e]

theorem determines_personal (u : Scale) (h : book c s = book c t) :
    ledger u s = ledger u t := by
  have h1 := comparison.mp ((equality c).mp h)
  apply (CapacityReading.ledger_iff u).mpr
  intro i
  apply ConsumptionCapacity.same_options.mpr
  obtain ⟨hf,hq,_⟩ := same_iff.mp (agree_iff.mp h1 i)
  simp only [ConsumptionCapacity.amount,Stock.available,hf,hq]

theorem personal_insufficient (u : Scale) :
    ledger u bobConsumed = ledger u retrieved ∧ book c bobConsumed ≠ book c retrieved := by
  refine ⟨CapacityReading.same_capacity u,fun h => ?_⟩
  have he := comparison.mp ((equality c).mp h)
  have := (same_iff.mp he.1).1
  exact (by decide : bobConsumed.alice.ready ≠ retrieved.alice.ready) this

theorem transition (a : Action) (s t : PhysicalState) :
    applyAction (move c a s t) (book c s) = book c t :=
  effect_realizes accounts (profile c).profile (person a.actor) s t

theorem forced_strain (s t : PhysicalState) (a : ActionSpec)
    (h : applyAction a (book c s) = book c t) (i : Fin 6) :
    a.logStrain i.val = Real.log (values c t i) - Real.log (values c s i) := by
  rw [formula,formula]
  exact active_strain_forced accounts (profile c).profile s t a h i

end

end RecognitionPhysics.Derivation.Economics.OpportunityLedger
