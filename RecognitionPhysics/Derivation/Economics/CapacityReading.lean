import RecognitionPhysics.Derivation.Economics.CapacityComparison

/-!
# Which differences do these two bonds detect?

For each person, a comparison multiplier determines exactly how many
consumptions are feasible allowing retrievals. Summing the two personal
costs counts each bond once. The common account reports this sum. An
immediate consumption, without time to retrieve, needs more information.
-/

namespace RecognitionPhysics.Derivation.Economics.CapacityReading

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open RecognitionPhysics.Ethics
open BondConservation Effects Harm Cost
open ConsumptionCapacity StockCalibration ResourceLedger

variable (c : Scale) {s t : PhysicalState} {i : Person}

theorem read_amount (s : PhysicalState) (i : Person) :
    (ledger c s).mult i.val * (c.offset i + c.need i) - c.offset i =
      (amount s i : ℝ) := by
  have h := c.pos i
  rw [multiplier,signal,ratio,div_mul_cancel₀ _ (by positivity)]
  ring

theorem read_iff :
    (ledger c s).mult i.val = (ledger c t).mult i.val ↔
      ∀ n, CanTake s i n ↔ CanTake t i n := by
  rw [same_options]
  constructor
  · intro h
    have hr := read_amount c s i
    rw [h,read_amount] at hr
    exact_mod_cast hr.symm
  · intro h
    rw [multiplier,multiplier,signal,signal,h]

theorem ledger_iff : ledger c s = ledger c t ↔
    ∀ i n, CanTake s i n ↔ CanTake t i n := by
  constructor
  · intro h i
    exact (read_iff c).mp (by rw [h])
  · intro h
    have he : (quantities c).profile s = (quantities c).profile t := by
      funext i
      simp only [Comparison.profile, quantities,same_options.mp (h i)]
    unfold ledger reading
    rw [he]

theorem total_once (s : PhysicalState) :
    (ledger c s).cost = (ledger c s).agentCost (person 0).val +
      (ledger c s).agentCost (person 1).val := by
  rw [individual_cost,individual_cost,← common_cost]
  rw [BondLedger.agentCost,common]
  rfl

theorem capacity_budget {as : List Action} (h : Execution s as t) {m n : ℕ}
    (ha : CanTake t 0 m) (hb : CanTake t 1 n) : m + n ≤ s.material := by
  have h0 : m ≤ t.alice.available := possible.mp ha
  have h1 : n ≤ t.bob.available := possible.mp hb
  exact (Nat.add_le_add h0 h1).trans (no_material_from_execution h)

theorem same_capacity :
    ledger c bobConsumed = ledger c retrieved := by
  apply (ledger_iff c).mpr
  intro j
  apply same_options.mpr
  fin_cases j <;> decide

theorem timing :
    (¬∃ u, PhysicalStep (.local 0 .consume) bobConsumed u) ∧
      (∃ u, PhysicalStep (.local 0 .consume) retrieved u) := by
  refine ⟨?_,finished,alice_consumption_step⟩
  rintro ⟨u,h⟩
  have := consume_requires_ready (own_step h)
  exact (Nat.lt_irrefl 0) this

theorem no_timing_test :
    ¬ ∃ p : BondLedger → Prop, ∀ s, p (ledger c s) ↔
      ∃ t, PhysicalStep (.local 0 .consume) s t := by
  rintro ⟨p,h⟩
  apply timing.1
  apply (h _).mp
  rw [same_capacity]
  exact (h _).mpr timing.2

end RecognitionPhysics.Derivation.Economics.CapacityReading
