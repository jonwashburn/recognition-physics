import RecognitionPhysics.Derivation.Exchange.UniformObservation

/-!
# Optimal size for each participant's register

Ask the register of a given participant to determine its own ordered
event list. Every word in the incident alphabet is attainable even when
the total number of events is bounded by n. Hence no smaller register
can meet this requirement. This is a local lower bound, without a
minimality assumption about the joint product of registers.
-/

namespace RecognitionPhysics.Derivation.Exchange.LocalCapacity

open RecognitionPhysics.Exchange.Histories
open WordRegister IncidentWords UniformObservation

variable {α β X : Type*} [DecidableEq α] {n : ℕ}

def Recovers (a : α) (n : ℕ) (C : List (Event α β) → X) : Prop :=
  ∀ h k, Bounded n h → Bounded n k → C h = C k →
    localHistory a h = localHistory a k

theorem lower_at [Finite α] [Finite β] (a : α) [Finite X] (C : List (Event α β) → X)
    (hC : Recovers a n C) : capacity (2 * ((Nat.card α - 1) * Nat.card β)) n ≤ Nat.card X := by
  haveI : Finite (Letter β a) := letters_finite a
  rw [← letters_card a]
  apply RegisterCapacity.lower (fun w : List (Letter β a) => C (flatten w))
  intro u v hu hv h
  have ha := hC (flatten u) (flatten v)
    (bounded_of_length (by simpa [flatten] using hu))
    (bounded_of_length (by simpa [flatten] using hv)) h
  simpa only [report_flatten] using (report_eq_iff _ _ _).mpr ha

theorem register_size [Finite α] [Finite β] (a : α) (n : ℕ) :
    Nat.card (Word (Letter β a) n) = capacity (2 * ((Nat.card α - 1) * Nat.card β)) n := by
  haveI : Finite (Letter β a) := letters_finite a
  rw [word_card, letters_card]

theorem attained [Finite α] [Finite β] (a : α) (n : ℕ) :
    Recovers a n (fun h : List (Event α β) => output n h a) := by
  intro h k hh hk he
  change output n h a = output n k a at he
  rw [← report_eq_iff, ← decode hh a, ← decode hk a, he]

theorem state_card [Finite α] [Finite β] (n : ℕ) :
    Nat.card (State α β n) =
      capacity (2 * ((Nat.card α - 1) * Nat.card β)) n ^ Nat.card α := by
  letI := Fintype.ofFinite α
  unfold State
  rw [Nat.card_pi]
  simp_rw [register_size]
  rw [Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card (α := α)]

theorem unbounded [Finite X] (e : Event α β) (C : List (Event α β) → X) :
    ∃ h k, C h = C k ∧ ¬ SwapEquiv h k := by
  obtain ⟨i,j,hl,he⟩ := RegisterCapacity.no_finite_code e C
  refine ⟨_,_,he,fun h => ?_⟩
  have hv := localHistory_eq_of_swapEquiv e.src h
  have he' := congrArg List.length hv
  simp [localHistory, touches_src] at he'
  exact (Nat.ne_of_lt hl) he'

end RecognitionPhysics.Derivation.Exchange.LocalCapacity
