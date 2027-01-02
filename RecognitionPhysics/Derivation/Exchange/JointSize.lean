import RecognitionPhysics.Derivation.Exchange.ObservationDimension

/-!
# When local and joint storage differ

If an exchange is possible, storing all local words independently
allocates states to impossible combinations. For two participants
one ordered report already specifies the entire history.
-/

namespace RecognitionPhysics.Derivation.Exchange.JointSize

open RecognitionPhysics.Exchange.Histories
open IncidentWords UniformObservation TracePermutation TraceCapacity
open RealizableReports WordRegister UniformUnitary

variable {α β : Type*} [DecidableEq α] {n : ℕ}

theorem shared_entry (x : Trace α β n) (e : Event α β) :
    e ∈ x.val e.src ↔ e ∈ x.val e.dst := by
  obtain ⟨h, _, he⟩ := x.property
  rw [← he]
  simp [view, localHistory, touches_src, touches_dst]

theorem missing_word (e : Event α β) (hn : 0 < n) :
    ¬ Function.Surjective (pack (α := α) (β := β) (n := n)) := by
  let w : Word (Letter β e.src) n := ⟨[⟨e, touches_src e⟩], hn⟩
  let y : State α β n := Function.update (start α β n) e.src w
  intro hf
  obtain ⟨x,hx⟩ := hf y
  have h := shared_entry x e
  rw [← recover_list x e.src, ← recover_list x e.dst, hx] at h
  simp [y, Function.update_of_ne (Ne.symm e.distinct), w, start, empty, flatten] at h

variable [Finite α] [Finite β]

theorem local_lower (a : α) (n : ℕ) :
    capacity (2 * ((Nat.card α - 1) * Nat.card β)) n ≤ Nat.card (Trace α β n) := by
  letI : Finite (Trace α β n) := finite_trace n
  exact LocalCapacity.lower_at a (stateOf n) (fun _ _ hh hk he =>
    localHistory_eq_of_swapEquiv a ((exact_state hh hk).mp he))

theorem strict_upper (e : Event α β) (hn : 0 < n) :
    Nat.card (Trace α β n) <
      capacity (2 * ((Nat.card α - 1) * Nat.card β)) n ^ Nat.card α := by
  letI : Finite (State α β n) := finite_state n
  letI : Finite (Trace α β n) := finite_trace n
  rw [← LocalCapacity.state_card]
  letI := Fintype.ofFinite (Trace α β n)
  letI := Fintype.ofFinite (State α β n)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective pack pack_injective (missing_word e hn)

theorem complete_at (a : α) (ha : ∀ e : Event α β, touches a e = true) (n : ℕ) :
    Nat.card (Trace α β n) = capacity (2 * ((Nat.card α - 1) * Nat.card β)) n := by
  apply le_antisymm _ (local_lower a n)
  haveI : Finite (Letter β a) := letters_finite _
  haveI : Finite (Word (Letter β a) n) := word_finite _ _
  rw [← LocalCapacity.register_size a]
  apply arbitrary_code_lower (fun h => output n h a)
  intro h k hh hk he
  have eq := LocalCapacity.attained a n h k hh hk he
  have hf (u : List (Event α β)) : localHistory a u = u := List.filter_eq_self.mpr fun e _ => ha e
  rw [hf, hf] at eq
  exact (swapEquiv_iff_localHistory_eq _ _).mpr fun _ => by rw [eq]

theorem two_people (β : Type*) [Finite β] (n : ℕ) :
    IsLeast {d : ℕ | HasObserver (Fin 2) β n d} (capacity (2 * Nat.card β) n) := by
  have ha (e : Event (Fin 2) β) : touches 0 e = true := by
    obtain ⟨s,t,h,v⟩ := e
    fin_cases s <;> fin_cases t <;> first | exact (h rfl).elim | rfl
  have h := ObservationDimension.minimum (Fin 2) β n
  rw [complete_at 0 ha n] at h
  simpa using h

theorem seven_of_forty_nine :
    IsLeast {d : ℕ | HasObserver (Fin 2) Unit 2 d} 7 ∧
      Nat.card (State (Fin 2) Unit 2) = 49 := by
  constructor
  · simpa [capacity] using two_people Unit 2
  · rw [LocalCapacity.state_card]
    simp [capacity]

end RecognitionPhysics.Derivation.Exchange.JointSize
