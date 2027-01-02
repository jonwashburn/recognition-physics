import RecognitionPhysics.Derivation.Exchange.RealizableReports

/-!
# A permutation on the realizable reports

The update depends only on the two incident lists. If both have room,
insert the event at their heads. Otherwise return to the start of this
event's path. Disjoint updates commute even on the boundary. The state
space consists of the realizable families of bounded local histories.
-/

namespace RecognitionPhysics.Derivation.Exchange.TracePermutation

open RecognitionPhysics.Exchange.Histories EventEvolution
open JointCycle UniformObservation RealizableReports IncidentWords WordRegister

variable {α β : Type*} [DecidableEq α] {n : ℕ}

abbrev Trace (α β : Type*) [DecidableEq α] (n : ℕ) :=
  { x : Report α β // Possible n x }

def initial (α β : Type*) [DecidableEq α] (n : ℕ) : Trace α β n :=
  ⟨view [], [], fun _ => by simp [localHistory], rfl⟩

theorem local_bound (x : Trace α β n) (a : α) : (x.val a).length ≤ n := by
  obtain ⟨h,hb,he⟩ := x.property
  rw [← he]
  exact hb a

def pack (x : Trace α β n) (a : α) : Word (Letter β a) n :=
  ⟨report a (x.val a), (report_length _ _).trans_le
    ((List.length_filter_le _ _).trans (local_bound x a))⟩

theorem recover_list (x : Trace α β n) (a : α) :
    flatten (pack x a).val = x.val a := by
  obtain ⟨h,_,he⟩ := x.property
  change flatten (report a (x.val a)) = x.val a
  rw [flatten_report, ← he]
  simp [view, localHistory]

theorem pack_injective : Function.Injective (pack (α := α) (β := β) (n := n)) := by
  intro x y h
  apply Subtype.ext
  funext a
  rw [← recover_list x a, ← recover_list y a, h]

theorem finite_trace [Finite α] [Finite β] (n : ℕ) : Finite (Trace α β n) := by
  haveI : Finite (State α β n) := finite_state n
  exact Finite.of_injective _ pack_injective

open scoped Classical

noncomputable def rotate (n : ℕ) (e : Event α β) : Report α β → Report α β :=
  update e (JointCycle.next n e)

theorem rotated (n : ℕ) (e : Event α β) (x : Report α β) :
    rotate n e x = put e (JointCycle.next n e (pair e x)) x := rfl

theorem injective (n : ℕ) (e : Event α β) : Function.Injective (rotate n e) :=
  (undo_update e (Function.leftInverse_invFun (next_injective n e))).injective

theorem preserves (e : Event α β) {x : Report α β} (hx : Possible n x) :
    Possible n (rotate n e x) := by
  obtain ⟨h,hb,rfl⟩ := hx
  rw [rotated, JointCycle.next]
  split
  · obtain ⟨k,hk⟩ := (decomposition e (pair e (view h))).2
    exact peel _ _ k hb hk
  · rename_i he
    have hl : height (pair e (view h)) ≤ n := max_le (hb _) (hb _)
    rw [put_add]
    exact ⟨e :: h, (cons_bounded _ _).mpr ⟨hb,lt_of_le_of_ne hl he⟩, rfl⟩

variable [Finite α] [Finite β]

noncomputable def perm (n : ℕ) (e : Event α β) : Equiv.Perm (Trace α β n) :=
  haveI : Finite (Trace α β n) := finite_trace n
  Equiv.ofBijective (fun x => ⟨rotate n e x.val, preserves e x.property⟩)
    (Finite.injective_iff_bijective.mp (by
      intro x y h
      exact Subtype.ext (injective n e (congrArg Subtype.val h))))

theorem perm_commutes (n : ℕ) :
    Independent (fun e : Event α β => perm n e) := by
  intro e f hd x
  apply Subtype.ext
  exact updates_independent (fun g => JointCycle.next n g) e f hd x.val

theorem step_on_view (e : Event α β) (h : List (Event α β)) (hb : Bounded n (e :: h))
    (x : Trace α β n) (hx : x.val = view h) : (perm n e x).val = view (e :: h) := by
  change rotate n e x.val = _
  rw [hx, rotated, JointCycle.next, if_neg (ne_of_lt ((cons_bounded _ _).mp hb).2), put_add]

end RecognitionPhysics.Derivation.Exchange.TracePermutation
