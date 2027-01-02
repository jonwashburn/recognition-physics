import RecognitionPhysics.Derivation.Exchange.UniformObservation
import RecognitionPhysics.Derivation.Exchange.JointCycle

/-!
# Removing a common run preserves realizability

An event at the head of both incident lists can be moved to the
front of a common history. Removing it changes no other list. This
also works for repeated copies of the event. These lemmas let the
observation use only states that a history can actually reach.
-/

namespace RecognitionPhysics.Derivation.Exchange.RealizableReports

open RecognitionPhysics.Exchange.Histories
open EventEvolution JointCycle UniformObservation

variable {α β : Type*} [DecidableEq α] {n : ℕ}

abbrev Report (α β : Type*) := α → List (Event α β)

def view (h : List (Event α β)) : Report α β := fun a => localHistory a h

def Possible (n : ℕ) (x : Report α β) : Prop :=
  ∃ h : List (Event α β), Bounded n h ∧ view h = x

def pair (e : Event α β) (x : Report α β) := (x e.src, x e.dst)

def put (e : Event α β) (p : JointCycle.Pair (Event α β)) (x : Report α β) :=
  update e (fun _ => p) x

theorem put_pair (e : Event α β) (x : Report α β) : put e (pair e x) x = x := by
  funext a
  by_cases hs : a = e.src
  · simp [put, pair, update, hs]
  · by_cases ht : a = e.dst
    · simp [put, pair, update, ht, e.distinct.symm]
    · simp [put, update, hs, ht]

theorem pair_cons (e : Event α β) (h : List (Event α β)) :
    pair e (view (e :: h)) = add e (pair e (view h)) := by
  simp [pair, view, localHistory, touches_src, touches_dst, add]

theorem put_cons (e : Event α β) (p : JointCycle.Pair (Event α β))
    (h : List (Event α β)) : put e p (view (e :: h)) = put e p (view h) := by
  funext a
  by_cases hs : a = e.src
  · simp [put, update, hs]
  · by_cases ht : a = e.dst
    · simp [put, update, ht]
    · have he : touches a e ≠ true := by simp [touches, Ne.symm hs, Ne.symm ht]
      simp [put, update, hs, ht, view, localHistory, he]

theorem put_add (e : Event α β) (h : List (Event α β)) :
    put e (add e (pair e (view h))) (view h) = view (e :: h) := by
  rw [← pair_cons, ← put_cons, put_pair]

theorem viewed_iff (h k : List (Event α β)) :
    view h = view k ↔ SwapEquiv h k := by
  rw [swapEquiv_iff_localHistory_eq]
  exact funext_iff

theorem cons_bounded (e : Event α β) (h : List (Event α β)) :
    Bounded n (e :: h) ↔ Bounded n h ∧ height (pair e (view h)) < n := by
  rw [height, max_lt_iff]
  change _ ↔ Bounded n h ∧ (localHistory e.src h).length < n ∧ (localHistory e.dst h).length < n
  constructor
  · intro hb
    have hs := hb e.src
    have ht := hb e.dst
    simp [localHistory, touches_src] at hs
    simp [localHistory, touches_dst] at ht
    refine ⟨fun a => ?_,hs,ht⟩
    have ha := hb a
    by_cases he : touches a e = true <;> simp [localHistory, he] at ha ⊢ <;> omega
  · rintro ⟨hb,hs,ht⟩ a
    by_cases he : touches a e = true
    · simp [touches] at he
      rcases he with rfl | rfl
      · simpa [localHistory, touches_src] using hs
      · simpa [localHistory, touches_dst] using ht
    · simpa [localHistory, he] using hb a

theorem peel (e : Event α β) (p : JointCycle.Pair (Event α β)) (k : ℕ)
    {h : List (Event α β)} (hb : Bounded n h)
    (he : pair e (view h) = prepend e p k) :
    Possible n (put e p (view h)) := by
  induction k generalizing h with
  | zero =>
    rw [prepend] at he
    rw [← he, put_pair]
    exact ⟨h, hb, rfl⟩
  | succ k ih =>
    rw [prepend] at he
    obtain ⟨t, ht⟩ := bring_forward e h
      ⟨_, congrArg Prod.fst he⟩ ⟨_, congrArg Prod.snd he⟩
    have hview := (viewed_iff _ _).mpr ht
    have hh : Bounded n (e :: t) := by
      intro a
      rw [← localHistory_eq_of_swapEquiv a ht]
      exact hb a
    rw [hview, put_cons]
    rw [hview, pair_cons] at he
    exact ih ((cons_bounded _ _).mp hh).1 (add_injective e he)

end RecognitionPhysics.Derivation.Exchange.RealizableReports
