import RecognitionPhysics.Derivation.Economics.CapacityReading

/-!
# Appropriation in the two-stock example

Production creates two available units using one raw unit and effort.
The following transfer takes the other person's only ready unit. The
whole can gain even while that person loses an option and their incident
cost rises. Here consent means only the published ledger inequality.
-/

namespace RecognitionPhysics.Derivation.Economics.Appropriation

open RecognitionPhysics.Economics.Foundation.ResourceDynamics
open RecognitionPhysics.Ethics
open BondConservation Effects Harm Cost Consent
open ConsumptionCapacity StockCalibration ResourceLedger CapacityComparison CapacityReading

def taking (actor : Person) : Action := .transfer actor 1 0

theorem actor_step (a : Person) : PhysicalStep (taking a) produced appropriated :=
  .toAlice a 0 0 0 0 0 0 _

theorem loses_option :
    CanTake produced 1 1 ∧ ¬ CanTake appropriated 1 1 := by
  simp only [possible]
  decide

theorem different_actors (c : Scale) :
    (advance c (taking 0) produced appropriated).agent ≠
      (advance c (taking 1) produced appropriated).agent ∧
    applyAction (advance c (taking 0) produced appropriated) (ledger c produced) =
      applyAction (advance c (taking 1) produced appropriated) (ledger c produced) ∧
    ∀ i, changeAt c (taking 0) produced appropriated i =
      changeAt c (taking 1) produced appropriated i := by
  refine ⟨?_,?_,fun i => ?_⟩
  · exact Nat.zero_ne_one
  · rw [realizes,realizes]
  · rw [change_eq,change_eq]

theorem both_signs (c : Scale) (ha : 3 ≤ c.need 0) (hb : 1 ≤ c.need 1) (a : Person) :
    changeAt c (taking a) produced appropriated 0 < 0 ∧
      0 < changeAt c (taking a) produced appropriated 1 :=
  ⟨relief_of_gain c _ (by decide) ha, harm_of_loss c _ hb (by decide)⟩

theorem no_ledger_consent (c : Scale) (hb : 1 ≤ c.need 1) (a : Person) :
    ¬ LedgerConsent (advance c (taking a) produced appropriated) (ledger c produced) 1 := by
  rw [ledgerConsent_iff_harm_nonpos]
  exact not_le.mpr (harm_of_loss c (taking a) (s := produced) (t := appropriated)
    (i := 1) hb (by decide))

noncomputable def exampleScale : Scale where
  offset := fun _ => 1
  pos := by intro; norm_num
  need := fun i => if i = 0 then 3 else 1

theorem cost_change :
    (ledger exampleScale appropriated).cost - (ledger exampleScale initial).cost =
        -(7 / 8 : ℝ) ∧
    (ledger exampleScale appropriated).agentCost 1 -
      (ledger exampleScale initial).agentCost 1 = (1 / 4 : ℝ) := by
  have right (s) : (ledger exampleScale s).agentCost 1 = charge exampleScale s 1 :=
    individual_cost _ _ 1
  simp only [total_once,individual_cost,right]
  norm_num [charge,Jcost,signal,ratio,exampleScale,amount,PhysicalState.stock,
    initial,appropriated,Stock.available]

theorem aggregate_and_local :
    Execution initial [.local 0 .produce,taking 0] appropriated ∧
    appropriated.material = initial.material ∧
    initial.available < appropriated.available ∧
    (ledger exampleScale appropriated).cost < (ledger exampleScale initial).cost ∧
    (ledger exampleScale initial).agentCost 1 < (ledger exampleScale appropriated).agentCost 1 ∧
    ¬ LedgerConsent (advance exampleScale (taking 0) produced appropriated)
      (ledger exampleScale produced) 1 := by
  have h := aggregate_gain_individual_loss
  refine ⟨h.1,(execution_conserves h.1).1,h.2.1,?_,?_,no_ledger_consent _ ?_ 0⟩
  · linarith [cost_change.1]
  · linarith [cost_change.2]
  · exact le_rfl

end RecognitionPhysics.Derivation.Economics.Appropriation
