import RecognitionPhysics.Derivation.Exchange.EventEvolution
import RecognitionPhysics.Derivation.Exchange.WordPermutations

/-!
# Which differences in a finite history can change a reversible observation?

A single participant may have different local histories even when the
total number of events is the same. We can distinguish the two orders
with permutations on a finite set. The number of positions needed is
at most one more than the length of the longer history.
-/

namespace RecognitionPhysics.Derivation.Exchange.FiniteObservation

open RecognitionPhysics.Exchange.Histories EventEvolution WordPermutations

variable {α β X : Type*} [DecidableEq α]

/-- Only events touching the chosen participant act. -/
def observe (a : α) (P : Event α β → Equiv.Perm X) (e : Event α β) : Equiv.Perm X :=
  if touches a e then P e else Equiv.refl X

theorem acts_independently (a : α) (P : Event α β → Equiv.Perm X) :
    Independent (fun e => observe a P e) := by
  intro e f hd x
  by_cases h : touches a e = true
  · have h' : touches a f ≠ true := by
      intro hf
      rcases hd with ⟨hss, hsd, hds, hdd⟩
      simp [touches] at h hf
      rcases h with h | h <;> rcases hf with hf | hf <;> grind
    simp [observe, h']
  · simp [observe, h]

theorem fold_local (a : α) (P : Event α β → Equiv.Perm X) (h : List (Event α β)) (x : X) :
    evolve (fun e => observe a P e) h x =
      (localHistory a h).foldl (fun n e => P e n) x := by
  induction h generalizing x with
  | nil => rfl
  | cons e h ih =>
    rw [evolve, ih]
    by_cases he : touches a e = true <;> simp [observe, he, localHistory]

def Separates (h k : List (Event α β)) (m : ℕ) : Prop :=
  ∃ (a : α) (P : Event α β → Equiv.Perm (Fin (m+1))),
    evolve (fun e => observe a P e) h 0 ≠ evolve (fun e => observe a P e) k 0

theorem witness {h k : List (Event α β)} {a : α}
    (hle : (localHistory a k).length ≤ (localHistory a h).length)
    (hne : localHistory a h ≠ localHistory a k) :
    Separates h k (localHistory a h).length := by
  classical
  let w := localHistory a h
  have hw := (detects w w le_rfl).mpr rfl
  refine ⟨a, letter w, ?_⟩
  rw [fold_local, fold_local]
  intro he
  apply hne
  apply (detects w _ hle).mp
  rw [← realization, ← he, realization]
  exact hw

theorem separates_iff (h k : List (Event α β)) :
    (∃ m ≤ max h.length k.length, Separates h k m) ↔ ¬ SwapEquiv h k := by
  constructor
  · rintro ⟨m, _, a, P, hne⟩ he
    exact hne (invariant (acts_independently a P) he 0)
  · rw [swapEquiv_iff_localHistory_eq]
    intro hn
    push Not at hn
    obtain ⟨a, ha⟩ := hn
    rcases le_total (localHistory a k).length (localHistory a h).length with hle | hle
    · exact ⟨_, le_trans (List.length_filter_le _ _) (le_max_left _ _), witness hle ha⟩
    · obtain ⟨a', P, hp⟩ := witness hle (Ne.symm ha)
      exact ⟨_, le_trans (List.length_filter_le _ _) (le_max_right _ _), a', P, Ne.symm hp⟩

/-- Agreement on every finite reversible action respecting disjointness
is equivalent to agreement of the participants' ordered lists. -/
theorem all_reversible_iff (h k : List (Event α β)) :
    (∀ m ≤ max h.length k.length, ∀ P : Event α β → Equiv.Perm (Fin (m+1)),
      Independent (fun e => P e) →
        evolve (fun e => P e) h 0 = evolve (fun e => P e) k 0) ↔
      ∀ a, localHistory a h = localHistory a k := by
  rw [← swapEquiv_iff_localHistory_eq]
  constructor
  · intro he
    by_contra hn
    obtain ⟨m, hm, a, P, hp⟩ := (separates_iff h k).mpr hn
    exact hp (he m hm (observe a P) (acts_independently a P))
  · exact fun hh _ _ _ hi => invariant hi hh 0

end RecognitionPhysics.Derivation.Exchange.FiniteObservation
