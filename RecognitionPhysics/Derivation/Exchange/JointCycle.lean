import Mathlib

/-!
# Closing a path of simultaneous additions

The two lists are written newest first. An event appears on both.
Strip only a common initial run of the very same event. In particular,
an event at the front of just one list cannot be removed.
-/

namespace RecognitionPhysics.Derivation.Exchange.JointCycle

variable {E : Type*}

abbrev Pair (E : Type*) := List E × List E

def height (p : Pair E) := max p.1.length p.2.length

def add (e : E) (p : Pair E) : Pair E := (e :: p.1, e :: p.2)

theorem height_add (e : E) (p : Pair E) : height (add e p) = height p + 1 := by
  simp [height, add, max_add_add_right]

theorem add_injective (e : E) : Function.Injective (add e) := by
  rintro ⟨s,t⟩ ⟨u,v⟩ h
  simpa [add] using h

def prepend (e : E) (p : Pair E) : ℕ → Pair E
  | 0 => p
  | n+1 => add e (prepend e p n)

theorem prepend_height (e : E) (p : Pair E) (n : ℕ) :
    height (prepend e p n) = height p + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prepend, height_add, ih, Nat.add_assoc]

variable [DecidableEq E]

def strip (e : E) : List E → List E → Pair E
  | x :: s, y :: t =>
    if x = e ∧ y = e then strip e s t else (x :: s, y :: t)
  | s,t => (s,t)

def base (e : E) (p : Pair E) := strip e p.1 p.2

theorem base_add (e : E) (p : Pair E) : base e (add e p) = base e p := by
  simp [base, add, strip]

theorem base_fixed (e : E) {p : Pair E} (h : ∀ t, p ≠ add e t) :
    base e p = p := by
  rcases p with ⟨_|⟨x,s⟩,_|⟨y,t⟩⟩ <;> try rfl
  have he : ¬(x = e ∧ y = e) := by
    rintro ⟨rfl,rfl⟩
    exact h (s,t) rfl
  simp [base, strip, he]

theorem decomposition (e : E) (p : Pair E) :
    (∀ t, base e p ≠ add e t) ∧
      ∃ k, p = prepend e (base e p) k := by
  by_cases h : ∃ t, p = add e t
  · obtain ⟨q, rfl⟩ := h
    obtain ⟨hb,k,hk⟩ := decomposition e q
    rw [base_add]
    exact ⟨hb, k+1, congrArg (add e) hk⟩
  · push Not at h
    rw [base_fixed e h]
    exact ⟨h, 0, rfl⟩
termination_by height p
decreasing_by
  rename_i hp
  rw [hp, height_add]
  omega

theorem reconstruct (e : E) (p : Pair E) :
    p = prepend e (base e p) (height p - height (base e p)) := by
  obtain ⟨k, hk⟩ := (decomposition e p).2
  have he := congrArg height hk
  rw [prepend_height] at he
  rw [show height p - height (base e p) = k by omega]
  exact hk

def next (n : ℕ) (e : E) (p : Pair E) : Pair E :=
  if height p = n then base e p else add e p

theorem next_injective (n : ℕ) (e : E) : Function.Injective (next n e) := by
  intro p q h
  unfold next at h
  split at h <;> split at h
  · have h1 := reconstruct e p
    rw [h, show height p = height q by omega] at h1
    exact h1.trans (reconstruct e q).symm
  · exact ((decomposition e p).1 q h).elim
  · exact ((decomposition e q).1 p h.symm).elim
  · exact add_injective _ h

end RecognitionPhysics.Derivation.Exchange.JointCycle
