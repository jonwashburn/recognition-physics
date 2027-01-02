import RecognitionPhysics.Derivation.Exchange.TracePermutation
import RecognitionPhysics.Derivation.Exchange.LocalCapacity

/-!
# Counting states by attainable histories

Starting from the empty report, store the most recent event first.
Every state in the permutation construction is reached by a bounded
history. Conversely, any finite code distinguishing all inequivalent
bounded histories requires at least this many states.
-/

namespace RecognitionPhysics.Derivation.Exchange.TraceCapacity

open RecognitionPhysics.Exchange.Histories EventEvolution RealizableReports
open UniformObservation TracePermutation WordRegister

variable {α β X : Type*} [DecidableEq α] {n : ℕ}

theorem reverse_bounded (h : List (Event α β)) :
    Bounded n h.reverse ↔ Bounded n h := by
  simp [Bounded, localHistory, List.filter_reverse]

theorem reverse_equiv (h k : List (Event α β)) :
    SwapEquiv h.reverse k.reverse ↔ SwapEquiv h k := by
  simp [swapEquiv_iff_localHistory_eq, localHistory, List.filter_reverse]

noncomputable def representative (x : Trace α β n) := x.property.choose

theorem bounded_rep (x : Trace α β n) : Bounded n (representative x) :=
  x.property.choose_spec.1

theorem view_rep (x : Trace α β n) : view (representative x) = x.val :=
  x.property.choose_spec.2

theorem rep_eq (x y : Trace α β n) :
    SwapEquiv (representative x) (representative y) ↔ x = y := by
  rw [← viewed_iff, view_rep, view_rep, Subtype.val_inj]

variable [Finite α] [Finite β]

noncomputable def stateOf (n : ℕ) (h : List (Event α β)) : Trace α β n :=
  evolve (fun e => perm n e) h (initial α β n)

omit [DecidableEq α] [Finite α] [Finite β] in
theorem evolve_append (T : Event α β → X → X)
    (u v : List (Event α β)) (x : X) :
    evolve T (u ++ v) x = evolve T v (evolve T u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem stateOf_reverse (h : List (Event α β)) (hb : Bounded n h) :
    (stateOf n h.reverse).val = view h := by
  induction h with
  | nil => rfl
  | cons e t ih =>
    have he : stateOf n (e :: t).reverse = perm n e (stateOf n t.reverse) := by
      rw [List.reverse_cons, stateOf, evolve_append]
      rfl
    rw [he]
    exact step_on_view _ _ hb _ (ih ((cons_bounded _ _).mp hb).1)

theorem stateOf_val (h : List (Event α β)) (hb : Bounded n h) :
    (stateOf n h).val = view h.reverse := by
  simpa only [List.reverse_reverse] using
    stateOf_reverse _ ((reverse_bounded _).mpr hb)

theorem all_states (x : Trace α β n) :
    ∃ h : List (Event α β), Bounded n h ∧ stateOf n h = x := by
  refine ⟨(representative x).reverse, (reverse_bounded _).mpr (bounded_rep x), ?_⟩
  exact Subtype.ext ((stateOf_reverse _ (bounded_rep x)).trans (view_rep x))

theorem exact_state {h k : List (Event α β)} (hh : Bounded n h) (hk : Bounded n k) :
    stateOf n h = stateOf n k ↔ SwapEquiv h k := by
  rw [← Subtype.val_inj, stateOf_val _ hh, stateOf_val _ hk, viewed_iff, reverse_equiv]

omit [Finite α] [Finite β] in
theorem arbitrary_code_injective (C : List (Event α β) → X)
    (hc : ∀ h k, Bounded n h → Bounded n k → C h = C k → SwapEquiv h k) :
    Function.Injective (fun x : Trace α β n => C (representative x)) := by
  intro x y he
  exact (rep_eq x y).mp (hc _ _ (bounded_rep x) (bounded_rep y) he)

omit [Finite α] [Finite β] in
theorem arbitrary_code_lower [Finite X] (C : List (Event α β) → X)
    (hc : ∀ h k, Bounded n h → Bounded n k → C h = C k → SwapEquiv h k) :
    Nat.card (Trace α β n) ≤ Nat.card X := by
  exact Nat.card_le_card_of_injective _ (arbitrary_code_injective C hc)

theorem product_upper (n : ℕ) :
    Nat.card (Trace α β n) ≤ capacity (2 * ((Nat.card α - 1) * Nat.card β)) n ^ Nat.card α := by
  haveI : Finite (State α β n) := finite_state n
  rw [← LocalCapacity.state_card]
  exact Nat.card_le_card_of_injective _ pack_injective

end RecognitionPhysics.Derivation.Exchange.TraceCapacity
