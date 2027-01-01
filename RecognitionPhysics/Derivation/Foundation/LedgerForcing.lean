import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.LawOfExistence
import RecognitionPhysics.Derivation.Foundation.DiscretenessForcing

/-!
# Reciprocal event pairs

An event records two indices and a positive ratio. Reversing it swaps the
indices and inverts the ratio. The proofs examine balance in lists of
these events. The ledger structure includes double entry as a premise.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace LedgerForcing

noncomputable section

open Real
open LawOfExistence

noncomputable def J (x : ℝ) : ℝ := (x + x⁻¹) / 2 - 1

theorem J_symmetric {x : ℝ} (_hx : x ≠ 0) : J x = J (x⁻¹) := by
  simp only [J, inv_inv]; ring

theorem J_symmetric_ratio {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    J (a / b) = J (b / a) := by
  have h1 : (a / b)⁻¹ = b / a := by field_simp
  rw [← h1]
  exact J_symmetric (div_ne_zero ha hb)

structure RecognitionEvent where
  source : ℕ
  target : ℕ
  ratio : ℝ
  ratio_pos : 0 < ratio
  deriving DecidableEq

noncomputable def reciprocal (e : RecognitionEvent) : RecognitionEvent := {
  source := e.target
  target := e.source
  ratio := e.ratio⁻¹
  ratio_pos := inv_pos.mpr e.ratio_pos
}

theorem reciprocal_reciprocal (e : RecognitionEvent) : reciprocal (reciprocal e) = e := by
  simp only [reciprocal, inv_inv]

theorem reciprocal_eq_iff (x e : RecognitionEvent) : reciprocal x = e ↔ x = reciprocal e := by
  constructor
  · intro h; rw [← h, reciprocal_reciprocal]
  · intro h; rw [h, reciprocal_reciprocal]

theorem reciprocal_inj (x e : RecognitionEvent) : reciprocal x = reciprocal e ↔ x = e := by
  constructor
  · intro h; rw [← reciprocal_reciprocal x, h, reciprocal_reciprocal]
  · intro h; rw [h]

noncomputable def event_cost (e : RecognitionEvent) : ℝ := J e.ratio

theorem reciprocity (e : RecognitionEvent) : event_cost e = event_cost (reciprocal e) := by
  simp only [event_cost, reciprocal]
  exact J_symmetric e.ratio_pos.ne'

def balanced_list (l : List RecognitionEvent) : Prop :=
  ∀ e, l.count e = l.count (reciprocal e)

structure EventLedger where
  events : List RecognitionEvent
  double_entry : balanced_list events

noncomputable def ledger_cost (L : EventLedger) : ℝ :=
  L.events.foldl (fun acc e => acc + event_cost e) 0

def balanced (L : EventLedger) : Prop := balanced_list L.events

theorem ledger_balanced (L : EventLedger) : balanced L := L.double_entry

noncomputable def net_flow (L : EventLedger) (agent : ℕ) : ℝ :=
  L.events.foldl (fun acc e =>
    if e.source = agent then acc + Real.log e.ratio
    else if e.target = agent then acc + Real.log e.ratio
    else acc) 0

def empty_ledger : EventLedger := {
  events := []
  double_entry := fun _ => by simp [List.count_nil]
}

theorem empty_ledger_balanced : balanced empty_ledger := empty_ledger.double_entry

theorem empty_ledger_cost : ledger_cost empty_ledger = 0 := by simp [ledger_cost, empty_ledger]

theorem empty_ledger_net_flow (agent : ℕ) : net_flow empty_ledger agent = 0 := by
  simp [net_flow, empty_ledger]

theorem log_reciprocal_cancel {r : ℝ} (_hr : r > 0) : Real.log r + Real.log (r⁻¹) = 0 := by
  rw [Real.log_inv]; ring

theorem paired_log_sum_zero (e : RecognitionEvent) :
    Real.log e.ratio + Real.log (reciprocal e).ratio = 0 := by
  simp only [reciprocal]
  exact log_reciprocal_cancel e.ratio_pos

noncomputable def flow_contribution (e : RecognitionEvent) (agent : ℕ) : ℝ :=
  if e.source = agent ∨ e.target = agent then Real.log e.ratio else 0

theorem flow_contribution_reciprocal (e : RecognitionEvent) (agent : ℕ) :
    flow_contribution e agent + flow_contribution (reciprocal e) agent = 0 := by
  unfold flow_contribution reciprocal
  simp only
  by_cases hs : e.source = agent
  · simp only [hs, true_or, ite_true, eq_comm, or_true]
    rw [← log_reciprocal_cancel e.ratio_pos]
  · by_cases ht : e.target = agent
    · simp only [hs, ht, true_or, ite_true, or_true]
      rw [← log_reciprocal_cancel e.ratio_pos]
    · simp only [hs, ht, false_or, ite_false]
      ring

theorem conservation_from_balance (L : EventLedger) (_hbal : balanced L) (agent : ℕ) :
    net_flow L agent = 0 := by
  have hbal : balanced_list L.events := _hbal

  have step_eq :
      ∀ (acc : ℝ) (e : RecognitionEvent),
        (if e.source = agent then acc + Real.log e.ratio
          else if e.target = agent then acc + Real.log e.ratio
          else acc)
          = acc + flow_contribution e agent := by
    intro acc e
    unfold flow_contribution
    by_cases hs : e.source = agent
    · simp [hs]
    · by_cases ht : e.target = agent
      · simp [hs, ht]
      · simp [hs, ht]

  have h_foldl :
      ∀ acc,
        L.events.foldl (fun acc e =>
            if e.source = agent then acc + Real.log e.ratio
            else if e.target = agent then acc + Real.log e.ratio
            else acc) acc
          =
        L.events.foldl (fun acc e => acc + flow_contribution e agent) acc := by
    intro acc
    induction L.events generalizing acc with
    | nil =>
        simp
    | cons e rest ih =>
        simp [List.foldl, step_eq]

  have h_foldl_sum :
      ∀ acc,
        L.events.foldl (fun acc e => acc + flow_contribution e agent) acc
          =
        acc + (L.events.map (fun e => flow_contribution e agent)).sum := by
    intro acc
    induction L.events generalizing acc with
    | nil =>
        simp
    | cons e rest ih =>
        simp [List.foldl, ih, add_assoc]

  have h_netflow :
      net_flow L agent
        = (L.events.map (fun e => flow_contribution e agent)).sum := by
    unfold net_flow
    rw [h_foldl 0]
    have := h_foldl_sum 0
    simpa using this

  let M : Multiset RecognitionEvent := (L.events : Multiset RecognitionEvent)
  let f : RecognitionEvent → ℝ := fun e => flow_contribution e agent

  have h_inj : Function.Injective reciprocal := by
    intro x y hxy
    exact (reciprocal_inj x y).1 hxy

  have hM : M = M.map reciprocal := by
    ext e
    have hcount_map : (M.map reciprocal).count e = M.count (reciprocal e) := by

      simpa [M, reciprocal_reciprocal] using
        (Multiset.count_map_eq_count' reciprocal M h_inj (reciprocal e))
    have hcount_bal : M.count e = M.count (reciprocal e) := by

      simpa [M] using (hbal e)
    calc
      M.count e = M.count (reciprocal e) := hcount_bal
      _ = (M.map reciprocal).count e := by simp [hcount_map]

  have hneg : ∀ e, f (reciprocal e) = -f e := by
    intro e
    have h := flow_contribution_reciprocal e agent

    linarith

  have hsum_neg :
      (M.map (fun e => -f e)).sum = -((M.map f).sum) := by
    induction M using Multiset.induction_on with
    | empty =>
        simp
    | @cons a s ih =>
        simp [ih, add_comm]

  have h_sum_eq_neg : (M.map f).sum = -((M.map f).sum) := by
    have h1 : (M.map f).sum = ((M.map reciprocal).map f).sum :=
      congrArg (fun s : Multiset RecognitionEvent => (s.map f).sum) hM
    have h2 : (M.map f).sum = (M.map (fun e => f (reciprocal e))).sum := by
      simpa [Multiset.map_map, Function.comp_apply] using h1
    have h3 : (M.map f).sum = (M.map (fun e => -f e)).sum := by
      have : (fun e => f (reciprocal e)) = (fun e => -f e) := by
        funext e
        exact hneg e
      simpa [this] using h2
    exact h3.trans hsum_neg

  have h_sum_zero : (M.map f).sum = 0 := by
    linarith [h_sum_eq_neg]

  rw [h_netflow]
  calc
    (L.events.map f).sum = (M.map f).sum := by simp [M]
    _ = 0 := h_sum_zero

theorem add_event_balanced_list (l : List RecognitionEvent) (h : balanced_list l) (e : RecognitionEvent) :
    balanced_list (e :: reciprocal e :: l) := by
  intro x
  unfold balanced_list at h

  simp only [List.count_cons]

  rw [h x]

  have key1 : (e == x) = (reciprocal e == reciprocal x) := by

    cases h1 : e == x
    ·
      have hne : e ≠ x := by simpa using h1
      have hne' : reciprocal e ≠ reciprocal x := fun h => hne ((reciprocal_inj e x).mp h)
      simp [hne', beq_eq_false_iff_ne]
    ·
      have heq : e = x := by simpa using h1
      have heq' : reciprocal e = reciprocal x := by rw [heq]
      simp [heq']
  have key2 : (reciprocal e == x) = (e == reciprocal x) := by
    cases h2 : reciprocal e == x
    ·
      have hne : reciprocal e ≠ x := by simpa using h2
      have hne' : e ≠ reciprocal x := fun h => hne (by rw [← reciprocal_reciprocal x, h, reciprocal_reciprocal])
      simp [hne', beq_eq_false_iff_ne]
    ·
      have heq : reciprocal e = x := by simpa using h2
      have heq' : e = reciprocal x := by rw [← heq, reciprocal_reciprocal]
      simp [heq']

  simp only [key1, key2]
  ring

noncomputable def add_event (L : EventLedger) (e : RecognitionEvent) : EventLedger := {
  events := e :: reciprocal e :: L.events
  double_entry := add_event_balanced_list L.events L.double_entry e
}

theorem add_event_balanced (L : EventLedger) (e : RecognitionEvent) :
    balanced (add_event L e) := (add_event L e).double_entry

theorem ledger_forcing_principle :
    (∀ x : ℝ, x ≠ 0 → J x = J (x⁻¹)) ∧
    (∀ e : RecognitionEvent, event_cost e = event_cost (reciprocal e)) ∧
    (∀ e : RecognitionEvent, Real.log e.ratio + Real.log (reciprocal e).ratio = 0) ∧
    (∃ L : EventLedger, balanced L ∧ ledger_cost L = 0)
  := ⟨fun _ hx => J_symmetric hx, reciprocity, paired_log_sum_zero,
     empty_ledger, empty_ledger_balanced, empty_ledger_cost⟩

end
end LedgerForcing
end Foundation
end RecognitionPhysics.Derivation
