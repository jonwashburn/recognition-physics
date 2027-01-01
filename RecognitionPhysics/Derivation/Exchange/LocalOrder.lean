import RecognitionPhysics.Exchange.Histories

/-!
# When local histories fit together

An event can occur several times. Its occurrence number is the number
of *later* copies of that same event. Filtering events by participant
preserves this number for every retained event. It is a mathematical
label on a finite list, with no clock or unique event identifier in the data.
-/

namespace RecognitionPhysics.Derivation.Exchange.LocalOrder

open RecognitionPhysics.Exchange.Histories

variable {α β : Type*}

abbrev Occurrence (α β : Type*) := Event α β × ℕ

section Numbering
variable {E : Type*} [DecidableEq E]

def numbered : List E → List (E × ℕ)
  | [] => []
  | x :: xs => (x, xs.count x) :: numbered xs

theorem mem_numbered (x : E) (i : ℕ) (xs : List E) :
    (x, i) ∈ numbered xs ↔ i < xs.count x := by
  induction xs with
  | nil => simp [numbered]
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp only [numbered, List.mem_cons, Prod.mk.injEq, true_and, ih,
        List.count_cons_self]
      omega
    · simp [numbered, ih, h, Ne.symm h]

theorem numbered_nodup (xs : List E) : (numbered xs).Nodup := by
  induction xs with
  | nil => simp [numbered]
  | cons x xs ih => simp [numbered, mem_numbered, ih]

theorem numbered_filter (p : E → Bool) (xs : List E) :
    numbered (xs.filter p) = (numbered xs).filter (fun t => p t.1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : p x = true
    · simp [numbered, h, List.count_filter h, ih]
    · simp [numbered, h, ih]

theorem ranked (xs : List E) :
    (numbered xs).Pairwise (fun x y => (numbered xs).idxOf x < (numbered xs).idxOf y) := by
  apply List.pairwise_iff_get.mpr
  intro i j hij
  have h := numbered_nodup xs
  simp only [List.get_eq_getElem]
  rw [h.idxOf_getElem i.val i.isLt, h.idxOf_getElem j.val j.isLt]
  exact hij

end Numbering

variable [DecidableEq α] [DecidableEq (Event α β)]

/-- Every participant reports only events involving that participant. -/
def Incident (L : α → List (Event α β)) : Prop :=
  ∀ a, ∀ e ∈ L a, touches a e = true

/-- The two participants agree about the number of copies of each event. -/
def Matched (L : α → List (Event α β)) : Prop :=
  ∀ e : Event α β, (L e.src).count e = (L e.dst).count e

/-- One participant reports the first occurrence before the second. -/
def Earlier (L : α → List (Event α β)) (x y : Occurrence α β) : Prop :=
  ∃ a, [x, y].Sublist (numbered (L a))

/-- No chain of local precedence returns to its starting occurrence. -/
def Acyclic (L : α → List (Event α β)) : Prop :=
  ∀ x, ¬ Relation.TransGen (Earlier L) x x

def Realizes (L : α → List (Event α β)) (h : List (Event α β)) : Prop :=
  ∀ a, localHistory a h = L a

omit [DecidableEq (Event α β)] in
theorem incident_of_realizes {L : α → List (Event α β)} {h} (hL : Realizes L h) :
    Incident L := by
  intro a e he
  rw [← hL a] at he
  exact (List.mem_filter.mp he).2

theorem matched_of_realizes {L : α → List (Event α β)} {h} (hL : Realizes L h) :
    Matched L := by
  intro e
  rw [← hL e.src, ← hL e.dst, localHistory, localHistory, List.count_filter (touches_src e),
    List.count_filter (touches_dst e)]

theorem ranked_of_realizes {L : α → List (Event α β)} {h} (hL : Realizes L h)
    {x y} (hxy : Earlier L x y) :
    (numbered h).idxOf x < (numbered h).idxOf y := by
  obtain ⟨a, ha⟩ := hxy
  rw [← hL a, localHistory, numbered_filter] at ha
  exact List.pairwise_iff_forall_sublist.mp (ranked h) (ha.trans List.filter_sublist)

omit [DecidableEq α] in
theorem no_cycle_of_rank {L : α → List (Event α β)} (r : Occurrence α β → ℕ)
    (hr : ∀ x y, Earlier L x y → r x < r y) : Acyclic L := by
  have strict : ∀ {x y}, Relation.TransGen (Earlier L) x y → r x < r y := by
    intro x y h
    induction h with
    | single h => exact hr _ _ h
    | tail _ hyz ih => exact lt_trans ih (hr _ _ hyz)
  exact fun _ h => lt_irrefl _ (strict h)

theorem acyclic_of_realizes {L : α → List (Event α β)} {h} (hL : Realizes L h) :
    Acyclic L :=
  no_cycle_of_rank (fun x => (numbered h).idxOf x) fun _ _ => ranked_of_realizes hL

omit [DecidableEq (Event α β)] in
theorem uniqueness {L : α → List (Event α β)} {h k} (hl : Realizes L h)
    (hk : Realizes L k) : SwapEquiv h k :=
  (swapEquiv_iff_localHistory_eq h k).mpr fun a => (hl a).trans (hk a).symm

end RecognitionPhysics.Derivation.Exchange.LocalOrder

