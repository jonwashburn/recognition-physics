import RecognitionPhysics.Exchange.Histories

/-!
# Transfers across a boundary

An event sends one unit from its source to its destination. Its data
can distinguish exchanges with identical endpoints. Net flux counts
incoming units minus outgoing units. The history seen in the region
includes internal transfers too. Restriction to this history preserves
the balances of the region's participants.
-/

namespace RecognitionPhysics.Derivation.Exchange.BoundaryTransfers

open RecognitionPhysics.Exchange.Histories

variable {α β : Type*} [DecidableEq α]

def balance (a : α) (h : List (Event α β)) : ℤ :=
  ((h.filter fun e => decide (e.dst = a)).length : ℤ) -
    ((h.filter fun e => decide (e.src = a)).length : ℤ)

def flux (s : Finset α) (h : List (Event α β)) : ℤ :=
  ∑ a ∈ s, balance a h

def retained (s : Finset α) (h : List (Event α β)) : List (Event α β) :=
  h.filter (fun e => decide (e.src ∈ s ∨ e.dst ∈ s))

theorem balance_cons (a : α) (e : Event α β) (h : List (Event α β)) :
    balance a (e :: h) = balance a h + (if e.dst = a then 1 else 0) -
      (if e.src = a then 1 else 0) := by
  by_cases hd : e.dst = a <;> by_cases hs : e.src = a <;>
    simp [balance, hd, hs] <;> omega

/-- All dependence on the new event is through its two endpoints. -/
theorem flux_cons (s : Finset α) (e : Event α β) (h : List (Event α β)) :
    flux s (e :: h) = flux s h + (if e.dst ∈ s then 1 else 0) -
      (if e.src ∈ s then 1 else 0) := by
  unfold flux
  simp only [balance_cons, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

theorem internal (s : Finset α) (e : Event α β) (h : List (Event α β))
    (hs : e.src ∈ s) (hd : e.dst ∈ s) :
    flux s (e :: h) = flux s h ∧ retained s (e :: h) = e :: retained s h := by
  simp [flux_cons, retained, hs, hd]

theorem whole [Fintype α] (h : List (Event α β)) :
    flux Finset.univ h = 0 ∧ retained Finset.univ h = h := by
  induction h with
  | nil => simp [flux, balance, retained]
  | cons e h ih => simp [flux_cons, retained, ih.1]

theorem retained_balance {s : Finset α} {a : α} (ha : a ∈ s) (h : List (Event α β)) :
    balance a (retained s h) = balance a h := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    by_cases hin : e.src ∈ s ∨ e.dst ∈ s
    · have hr : retained s (e :: h) = e :: retained s h := by simp [retained, hin]
      rw [hr, balance_cons, balance_cons, ih]
    · have hr : retained s (e :: h) = retained s h := by simp [retained, hin]
      have hs : e.src ≠ a := fun h => hin (.inl (h ▸ ha))
      have hd : e.dst ≠ a := fun h => hin (.inr (h ▸ ha))
      simp [hr, ih, balance_cons, hs, hd]

theorem retained_flux (s : Finset α) (h : List (Event α β)) :
    flux s (retained s h) = flux s h :=
  Finset.sum_congr rfl fun _ ha => retained_balance ha h

/-- Nested observation preserves order and repetitions, even at a boundary. -/
theorem restrict_twice {s t : Finset α} (hst : s ⊆ t) (h : List (Event α β)) :
    retained s (retained t h) = retained s h := by
  unfold retained
  rw [List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases he : e.src ∈ s ∨ e.dst ∈ s
  · have ht : e.src ∈ t ∨ e.dst ∈ t := he.imp (@hst _) (@hst _)
    simp [he, ht]
  · simp [he]

theorem retained_equiv (s : Finset α) {h k : List (Event α β)} (hk : SwapEquiv h k) :
    SwapEquiv (retained s h) (retained s k) := by
  unfold retained
  induction hk with
  | refl _ => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cons e _ ih =>
    rw [List.filter_cons, List.filter_cons]
    split
    · exact .cons e ih
    · exact ih
  | swap_disjoint e f h hef =>
    simp only [List.filter_cons]
    split <;> split
    · exact .swap_disjoint _ _ _ hef
    all_goals exact .refl _

theorem flux_equiv (s : Finset α) {h k : List (Event α β)} (hk : SwapEquiv h k) :
    flux s h = flux s k := by
  induction hk with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | cons e _ ih => rw [flux_cons, flux_cons, ih]
  | swap_disjoint _ _ _ _ => simp only [flux_cons]; ring

/-- Sum on a union counts the overlapping participants exactly once. -/
theorem flux_union (s t : Finset α) (h : List (Event α β)) :
    flux (s ∪ t) h + flux (s ∩ t) h = flux s h + flux t h :=
  by
    unfold flux
    exact Finset.sum_union_inter

end RecognitionPhysics.Derivation.Exchange.BoundaryTransfers

