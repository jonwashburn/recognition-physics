import RecognitionPhysics.Derivation.Exchange.RegisterCapacity
import RecognitionPhysics.Derivation.Exchange.FiniteObservation

/-!
# The event alphabet at one participant

A participant can read the whole ordered event including its two
endpoints. The possible letters at a participant are exactly the events
that involve that participant. A list of these letters is itself a
possible history of the network.
-/

namespace RecognitionPhysics.Derivation.Exchange.IncidentWords

open RecognitionPhysics.Exchange.Histories

variable {α β : Type*}

theorem events_finite [Finite α] [Finite β] : Finite (Event α β) := by
  apply Finite.of_injective (fun e : Event α β => (e.src, e.dst, e.data))
  rintro ⟨s,t,h,x⟩ ⟨s',t',h',x'⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rfl

variable [DecidableEq α]

abbrev Letter (β : Type*) (a : α) := { e : Event α β // touches a e = true }

theorem letters_finite [Finite α] [Finite β] (a : α) : Finite (Letter β a) := by
  haveI := events_finite (α := α) (β := β)
  infer_instance

def report (a : α) : List (Event α β) → List (Letter β a)
  | [] => []
  | e :: h => if he : touches a e = true then ⟨e, he⟩ :: report a h else report a h

def flatten {a : α} (w : List (Letter β a)) : List (Event α β) := w.map Subtype.val

theorem flatten_report (a : α) (h : List (Event α β)) :
    flatten (report a h) = localHistory a h := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    unfold flatten localHistory at *
    by_cases he : touches a e = true <;> simp [he, report, ih]

theorem report_flatten {a : α} (w : List (Letter β a)) :
    report a (flatten w) = w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    change report a (e.val :: flatten w) = e :: w
    rw [report, dif_pos e.property, ih]

theorem report_length (a : α) (h : List (Event α β)) :
    (report a h).length = (localHistory a h).length := by
  rw [← flatten_report, flatten, List.length_map]

theorem report_eq_iff (a : α) (h k : List (Event α β)) :
    report a h = report a k ↔ localHistory a h = localHistory a k := by
  rw [← flatten_report, ← flatten_report]
  exact ⟨congrArg flatten, fun he => by
    simpa only [report_flatten] using congrArg (report a) he⟩

def describe (a : α) : Letter β a ≃ Bool × { b : α // b ≠ a } × β where
  toFun e :=
    if hs : e.val.src = a then
      (true, ⟨e.val.dst, fun h => e.val.distinct (hs.trans h.symm)⟩, e.val.data)
    else (false, ⟨e.val.src, hs⟩, e.val.data)
  invFun
    | (true,b,v) => ⟨⟨a,b.val,Ne.symm b.property,v⟩, by simp [touches]⟩
    | (false,b,v) => ⟨⟨b.val,a,b.property,v⟩, by simp [touches]⟩
  left_inv := by
    rintro ⟨⟨s,t,h,v⟩,ht⟩
    simp [touches] at ht
    rcases ht with rfl | rfl
    · simp
    · simp [h]
  right_inv := by rintro ⟨_|_,⟨b,hb⟩,v⟩ <;> simp [hb]

theorem letters_card [Finite α] [Finite β] (a : α) :
    Nat.card (Letter β a) = 2 * ((Nat.card α - 1) * Nat.card β) := by
  rw [Nat.card_congr (describe a), Nat.card_prod, Nat.card_prod]
  letI := Fintype.ofFinite α
  letI := Fintype.ofFinite β
  simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]

end RecognitionPhysics.Derivation.Exchange.IncidentWords
