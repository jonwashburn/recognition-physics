import RecognitionPhysics.Derivation.Exchange.IncidentWords

/-!
# A single reversible observation for every bounded history

Choose the register at each participant once. Each event permutes
the two incident registers, leaving all others fixed. Reading the
registers distinguishes any two history classes for which each
participant sees at most n events. The total length may exceed n.
-/

namespace RecognitionPhysics.Derivation.Exchange.UniformObservation

open RecognitionPhysics.Exchange.Histories
open EventEvolution IncidentWords WordRegister

variable {α β : Type*} [DecidableEq α]

abbrev State (α β : Type*) [DecidableEq α] (n : ℕ) :=
  (a : α) → Word (Letter β a) n

def start (α β : Type*) [DecidableEq α] (n : ℕ) : State α β n :=
  fun _ => empty _ n

def Bounded (n : ℕ) (h : List (Event α β)) : Prop :=
  ∀ a, (localHistory a h).length ≤ n

theorem bounded_of_length {n : ℕ} {h : List (Event α β)} (hh : h.length ≤ n) :
    Bounded n h := fun a => le_trans (List.length_filter_le (touches a) h) hh

variable [Finite α] [Finite β]

theorem finite_state (n : ℕ) : Finite (State α β n) := by
  letI (a : α) : Finite (Letter β a) := letters_finite _
  letI (a : α) : Finite (Word (Letter β a) n) := word_finite _ _
  unfold State
  infer_instance

open scoped Classical

noncomputable def changeAt (n : ℕ) (a : α) (e : Event α β) :
    Equiv.Perm (Word (Letter β a) n) :=
  haveI : Finite (Letter β a) := letters_finite a
  if h : touches a e = true then step n (⟨e,h⟩ : Letter β a) else Equiv.refl _

noncomputable def action (n : ℕ) (e : Event α β) : Equiv.Perm (State α β n) where
  toFun w a := changeAt n a e (w a)
  invFun w a := (changeAt n a e).symm (w a)
  left_inv w := funext fun a => Equiv.symm_apply_apply (changeAt n a e) (w a)
  right_inv w := funext fun a => Equiv.apply_symm_apply (changeAt n a e) (w a)

theorem untouched {n : ℕ} {a : α} {e : Event α β} (h : touches a e ≠ true)
    (w : State α β n) : action n e w a = w a := by
  change changeAt n a e _ = _
  simp [changeAt, h]

theorem commuting (n : ℕ) :
    Independent (fun e : Event α β => action n e) := by
  intro e f hd w
  funext a
  change changeAt n a e (changeAt n a f _) = changeAt n a f (changeAt n a e _)
  by_cases h : touches a e = true
  · have hf : touches a f ≠ true := by
      intro ht
      rcases hd with ⟨hss, hsd, hds, hdd⟩
      simp [touches] at h ht
      rcases h with h | h <;> rcases ht with ht | ht <;> grind
    simp [changeAt,hf]
  · simp [changeAt,h]

variable {n : ℕ}

theorem at_register (a : α) (h : List (Event α β)) (w : State α β n)
    [Finite (Letter β a)] :
    evolve (fun e => action n e) h w a =
      (report a h).foldl (fun u x => step n x u) (w a) := by
  induction h generalizing w with
  | nil => rfl
  | cons e h ih =>
    rw [evolve, ih, report]
    change List.foldl _ (changeAt n a e (w a)) _ = _
    by_cases he : touches a e = true <;> simp [he, changeAt]

noncomputable def output (n : ℕ) (h : List (Event α β)) : State α β n :=
  evolve (fun e => action n e) h (start α β n)

theorem decode {h : List (Event α β)} (hh : Bounded n h) (a : α) :
    (output n h a).val.reverse = report a h := by
  haveI : Finite (Letter β a) := letters_finite _
  have hr : (report a h).length ≤ n := (report_length _ _).trans_le (hh a)
  unfold output
  rw [at_register]
  change (RegisterCapacity.read n (report a h)).val.reverse = _
  rw [RegisterCapacity.record _ hr, List.reverse_reverse]

theorem distinguish {h k : List (Event α β)} (hh : Bounded n h) (hk : Bounded n k) :
    output n h = output n k ↔ SwapEquiv h k := by
  constructor
  · intro he
    apply (swapEquiv_iff_localHistory_eq _ _).mpr
    intro a
    rw [← report_eq_iff, ← decode hh a, ← decode hk a, he]
  · exact fun he => invariant (commuting n) he _

end RecognitionPhysics.Derivation.Exchange.UniformObservation
