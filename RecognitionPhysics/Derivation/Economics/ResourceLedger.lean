import RecognitionPhysics.Derivation.Economics.MutualBonds
import RecognitionPhysics.Derivation.Economics.StockCalibration

/-!
# Two claims on a common provision account

Vertices zero and one are the two people. Vertex two is a common account,
with one distinct liability account per person. There is no third stock.
Each person sees one bond. The common endpoint sees both bonds exactly
once. A positive offset and a requirement for each person remain explicit.
-/

namespace RecognitionPhysics.Derivation.Economics.ResourceLedger

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open RecognitionPhysics.Ethics
open BondConservation Effects Harm Cost
open ConsumptionCapacity StockCalibration

noncomputable section

def person (i : Person) : Fin 3 := i.castSucc

def chart : Chart 3 2 2 where
  src := person
  dst := fun _ => 2
  src_ne_dst := by intro e; fin_cases e <;> decide
  assetAcct := id
  liabAcct := id
  asset_inj := fun _ _ _ h => h
  liab_inj := fun _ _ _ h => h
  asset_ne_liab := by intro e e' h; fin_cases e <;> contradiction

structure Scale where
  offset : Person → ℝ
  pos : ∀ i, 0 < offset i
  need : Person → ℕ

variable (c : Scale)

def quantities : Comparison PhysicalState 2 where
  actual := fun s i => c.offset i + amount s i
  required := fun _ i => c.offset i + c.need i
  actual_pos := by intro s i; exact add_pos_of_pos_of_nonneg (c.pos i) (by positivity)
  required_pos := by intro s i; exact add_pos_of_pos_of_nonneg (c.pos i) (by positivity)

def ledger (s : PhysicalState) : BondLedger :=
  reading chart (quantities c).profile s

def advance (a : Action) (s t : PhysicalState) : ActionSpec :=
  effect (quantities c).profile (person a.actor) s t

def charge (s : PhysicalState) (i : Person) : ℝ :=
  Jcost (signal i (c.need i) (c.offset i) s)

theorem multiplier (s : PhysicalState) (i : Person) :
    (ledger c s).mult i.val = signal i (c.need i) (c.offset i) s :=
  comparison_multiplier chart (quantities c) s i

theorem individual (s : PhysicalState) (i : Person) :
    (ledger c s).incidentBonds (person i).val = {i.val} := by
  ext b
  simp only [BondLedger.incidentBonds, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hb,h⟩
    have hl : b < 2 := mem_bondIds_iff.mp hb
    simp only [ledger,reading,ofFlow,chart,person,Fin.val_castSucc,dif_pos hl] at h
    change b = i.val ∨ 2 = i.val at h
    exact h.resolve_right (fun hh => (Nat.ne_of_lt i.isLt) hh.symm)
  · rintro rfl
    exact ⟨mem_bondIds_iff.mpr i.isLt, Or.inl (by simp [ledger,reading,ofFlow,chart,i.isLt])⟩

theorem individual_cost (s : PhysicalState) (i : Person) :
    (ledger c s).agentCost (person i).val = charge c s i := by
  rw [BondLedger.agentCost, individual, Finset.sum_singleton, multiplier]
  rfl

theorem common (s : PhysicalState) :
    (ledger c s).incidentBonds 2 = bondIds 2 := by
  apply Finset.filter_true_of_mem
  intro b hb
  have hl : b < 2 := mem_bondIds_iff.mp hb
  exact Or.inr (by simp [ledger,reading,ofFlow,chart,hl])

theorem common_cost (s : PhysicalState) :
    (ledger c s).agentCost 2 = charge c s 0 + charge c s 1 := by
  rw [BondLedger.agentCost, common]
  have pair : bondIds 2 = {0,1} := by decide
  rw [pair, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  exact congrArg₂ (fun x y => Jcost x + Jcost y) (multiplier c s 0) (multiplier c s 1)

theorem realizes (a : Action) (s t : PhysicalState) :
    applyAction (advance c a s t) (ledger c s) = ledger c t :=
  effect_realizes chart (quantities c).profile (person a.actor) s t

theorem forced (s t : PhysicalState) (a : ActionSpec)
    (h : applyAction a (ledger c s) = ledger c t) (i : Person) :
    a.logStrain i.val =
      Real.log (signal i (c.need i) (c.offset i) t) -
        Real.log (signal i (c.need i) (c.offset i) s) :=
  active_strain_forced chart (quantities c).profile s t a h i

def changeAt (a : Action) (s t : PhysicalState) (i : Person) : ℝ :=
  harm (person a.actor).val (person i).val (advance c a s t) (ledger c s) rfl

theorem change_eq (a : Action) (s t : PhysicalState) (i : Person) :
    changeAt c a s t i = charge c t i - charge c s i := by
  rw [changeAt,harm,realizes,individual_cost,individual_cost]

theorem total_change (a : Action) (s t : PhysicalState) :
    harm (person a.actor).val 2 (advance c a s t) (ledger c s) rfl =
      changeAt c a s t 0 + changeAt c a s t 1 := by
  rw [harm,realizes,common_cost,common_cost,change_eq,change_eq]
  ring

end

end RecognitionPhysics.Derivation.Economics.ResourceLedger
