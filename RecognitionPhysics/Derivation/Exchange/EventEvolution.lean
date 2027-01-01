import RecognitionPhysics.Exchange.Histories

/-!
# Which evolutions depend only on the local order?

We apply actions in list order. Equality on histories with the same local
orders is equivalent to commutation on disjoint pairs. Locality suffices
for this commutation even when the two actions use different functions.
-/

namespace RecognitionPhysics.Derivation.Exchange.EventEvolution

open RecognitionPhysics.Exchange.Histories

variable {α β X : Type*}

def evolve (T : Event α β → X → X) : List (Event α β) → X → X
  | [], x => x
  | e :: h, x => evolve T h (T e x)

def Independent (T : Event α β → X → X) : Prop :=
  ∀ e f, DisjointEnds e f → Function.Commute (T e) (T f)

theorem invariant {T : Event α β → X → X} (ht : Independent T)
    {h k : List (Event α β)} (hk : SwapEquiv h k) (x : X) : evolve T h x = evolve T k x := by
  induction hk generalizing x with
  | refl _ => rfl
  | symm _ ih => exact (ih x).symm
  | trans _ _ ih ih' => exact (ih x).trans (ih' x)
  | cons e _ ih => exact ih (T e x)
  | swap_disjoint e f h hd => simp only [evolve, ht e f hd x]

theorem local_order_iff [DecidableEq α] (T : Event α β → X → X) :
    (∀ h k, (∀ a, localHistory a h = localHistory a k) → ∀ x, evolve T h x = evolve T k x) ↔
      Independent T := by
  constructor
  · intro H e f hd x
    exact (H [e, f] [f, e]
      ((swapEquiv_iff_localHistory_eq _ _).mp (.swap_disjoint e f [] hd)) x).symm
  · exact fun h h₁ h₂ he x => invariant h ((swapEquiv_iff_localHistory_eq _ _).mpr he) x

theorem reversible {T R : Event α β → X → X}
    (h : ∀ e, Function.LeftInverse (R e) (T e))
    (l : List (Event α β)) : Function.LeftInverse (evolve R l.reverse) (evolve T l) := by
  have happend : ∀ (u v : List (Event α β)) (x : X),
      evolve R (u ++ v) x = evolve R v (evolve R u x) := by
    intro u v x
    induction u generalizing x with
    | nil => rfl
    | cons _ _ ih => exact ih _
  intro x
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    rw [List.reverse_cons, happend, evolve, evolve, evolve, ih]
    exact h e x

variable [DecidableEq α]

/-- A step changes exactly the two designated coordinates, or a subset of them. -/
def update (e : Event α β) (f : X × X → X × X) (v : α → X) (a : α) : X :=
  if a = e.src then (f (v e.src, v e.dst)).1
  else if a = e.dst then (f (v e.src, v e.dst)).2
  else v a

theorem read_update (e : Event α β) (f : X × X → X × X) (v : α → X) :
    (update e f v e.src, update e f v e.dst) = f (v e.src, v e.dst) := by
  simp [update, e.distinct.symm]

theorem undo_update (e : Event α β) {f g : X × X → X × X}
    (hf : Function.LeftInverse g f) :
    Function.LeftInverse (update e g) (update e f) := by
  intro v
  funext a
  rw [update, read_update, hf _]
  by_cases h : a = e.src
  · simp [h]
  · by_cases h' : a = e.dst
    · simp [h', e.distinct.symm]
    · simp [update, h, h']

theorem updates_independent (f : Event α β → X × X → X × X) :
    Independent (fun e => update e (f e)) := by
  intro e g hd v
  rcases hd with ⟨hss, hsd, hds, hdd⟩
  funext a
  by_cases hs : a = e.src
  · subst a
    simp [update, hss, hsd, hds, hdd]
  by_cases ht : a = e.dst
  · subst a
    simp [update, hss, hsd, hds, hdd, hs]
  simp [update, hs, ht, hss.symm, hsd.symm, hds.symm, hdd.symm]

end RecognitionPhysics.Derivation.Exchange.EventEvolution

