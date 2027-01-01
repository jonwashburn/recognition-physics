import RecognitionPhysics.Derivation.Exchange.LocalOrder

/-! # Selecting an event without imposing a global clock -/

namespace RecognitionPhysics.Derivation.Exchange.CommonFront

open RecognitionPhysics.Exchange.Histories LocalOrder

variable {α β : Type*} [DecidableEq α] [DecidableEq (Event α β)]
variable {L : α → List (Event α β)}

/-- A copy reported by one participant occurs in the other participant's list. -/
theorem shared (inc : Incident L) (hm : Matched L)
    {e : Event α β} {k : ℕ} {a : α} (hx : (e, k) ∈ numbered (L a))
    (b : α) (hb : touches b e = true) : (e, k) ∈ numbered (L b) := by
  rw [mem_numbered] at hx ⊢
  have he : e ∈ L a := by
    by_contra hn
    rw [List.count_eq_zero.mpr hn] at hx
    omega
  have ha := inc a e he
  simp only [touches, decide_eq_true_eq] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact hx | rw [hm e] at hx | rw [hm e]
  all_goals exact hx

omit [DecidableEq α] in
theorem earliest [Fintype α] (ha : Acyclic L) (hne : ∃ a, L a ≠ []) :
    ∃ x : Occurrence α β, (∃ a, x ∈ numbered (L a)) ∧ ∀ y, ¬ Earlier L y x := by
  let s : Finset (Occurrence α β) := Finset.univ.biUnion fun a => (numbered (L a)).toFinset
  have hs : ∀ x, x ∈ s ↔ ∃ a, x ∈ numbered (L a) := by simp [s]
  have sn : Set.Nonempty (Set.univ : Set ↥s) := by
    obtain ⟨a, h⟩ := hne
    cases he : L a with
    | nil => exact (h he).elim
    | cons e t =>
      have hmem : (e, t.count e) ∈ s :=
        (hs _).mpr ⟨a, by simp [he, numbered]⟩
      exact ⟨⟨_, hmem⟩, Set.mem_univ _⟩
  let r : ↥s → ↥s → Prop := fun x y => Relation.TransGen (Earlier L) x.val y.val
  haveI : IsTrans ↥s r := ⟨fun _ _ _ h k => Relation.TransGen.trans h k⟩
  haveI : IsIrrefl ↥s r := ⟨fun x => ha x.val⟩
  obtain ⟨x, _, hx⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min _ sn
  refine ⟨x.val, (hs _).mp x.property, ?_⟩
  intro y hy
  have hmem : y ∈ s := by
    obtain ⟨a, h⟩ := hy
    exact (hs y).mpr ⟨a, h.subset (by simp)⟩
  exact hx ⟨y, hmem⟩ (Set.mem_univ _) (.single hy)

omit [DecidableEq α] in
theorem first {e : Event α β} {k : ℕ} (hx : ∀ y, ¬ Earlier L y (e, k))
    {a : α} (he : (e, k) ∈ numbered (L a)) : ∃ t, L a = e :: t := by
  cases h : L a with
  | nil => simp [h, numbered] at he
  | cons f t =>
    rw [h, numbered, List.mem_cons] at he
    rcases he with he | he
    · have hfe : e = f := congrArg Prod.fst he
      exact ⟨t, by rw [hfe]⟩
    · exfalso
      apply hx (f, t.count f)
      refine ⟨a, ?_⟩
      rw [h, numbered]
      exact List.Sublist.cons₂ _ (List.singleton_sublist.mpr he)

theorem common_front [Fintype α] (inc : Incident L) (hm : Matched L) (ha : Acyclic L)
    (hne : ∃ a, L a ≠ []) :
    ∃ e : Event α β, ∀ a, touches a e = true → ∃ t, L a = e :: t := by
  obtain ⟨⟨e, k⟩, ⟨a, hx⟩, hn⟩ := earliest ha hne
  exact ⟨e, fun b hb => first hn (shared inc hm hx b hb)⟩

end RecognitionPhysics.Derivation.Exchange.CommonFront

