import RecognitionPhysics.Derivation.Exchange.CommonFront

/-!
# Existence and uniqueness of a shared finite history

Participants report whole events. For every event the endpoints must
report the same multiplicity. Agreement of these counts need not imply
agreement of orders. An obstruction is a cycle among the occurrences
ordered in individual lists. Those cycles are the only further obstruction.
-/

namespace RecognitionPhysics.Derivation.Exchange.SharedHistory

open RecognitionPhysics.Exchange.Histories LocalOrder CommonFront

variable {α β : Type*} [DecidableEq α]
variable {L : α → List (Event α β)} {e : Event α β}

def Front (e : Event α β) (L : α → List (Event α β)) : Prop :=
  ∀ a, touches a e = true → ∃ t, L a = e :: t

def remainder (e : Event α β) (L : α → List (Event α β)) (a : α) : List (Event α β) :=
  if touches a e then (L a).tail else L a

theorem decompose (hf : Front e L) (a : α) :
    L a = if touches a e then e :: remainder e L a else remainder e L a := by
  by_cases ha : touches a e = true
  · obtain ⟨t, ht⟩ := hf a ha
    simp [remainder, ha, ht]
  · simp [remainder, ha]

theorem incident_remainder (hi : Incident L) (hf : Front e L) :
    Incident (remainder e L) := by
  intro a f ha
  apply hi a
  rw [decompose hf a]
  split <;> simp [ha]

theorem shorter [Fintype α] (hf : Front e L) :
    ∑ a, (remainder e L a).length < ∑ a, (L a).length := by
  apply Finset.sum_lt_sum
  · intro a _
    conv_rhs => rw [decompose hf a]
    split <;> simp
  · refine ⟨e.src, Finset.mem_univ _, ?_⟩
    conv_rhs => rw [decompose hf e.src]
    simp [touches_src]

variable [DecidableEq (Event α β)]

theorem count_step (hf : Front e L) (a : α) (f : Event α β)
    (ha : touches a f = true) :
    (L a).count f = (remainder e L a).count f + if e = f then 1 else 0 := by
  conv_lhs => rw [decompose hf a]
  by_cases he : e = f
  · subst f
    simp [ha]
  · split <;> simp [he]

theorem matched_remainder (hm : Matched L) (hf : Front e L) :
    Matched (remainder e L) := by
  intro f
  have h := hm f
  rw [count_step hf _ f (touches_src f), count_step hf _ f (touches_dst f)] at h
  exact Nat.add_right_cancel h

theorem acyclic_remainder (ha : Acyclic L) (hf : Front e L) :
    Acyclic (remainder e L) := by
  have step : ∀ x y, Earlier (remainder e L) x y → Earlier L x y := by
    rintro x y ⟨a, h⟩
    refine ⟨a, ?_⟩
    rw [decompose hf a]
    split
    · rw [numbered]
      exact h.cons _
    · exact h
  exact fun x h => ha x (Relation.TransGen.mono step h)

theorem exists_history [Fintype α] {L : α → List (Event α β)} (hi : Incident L) (hm : Matched L) (ha : Acyclic L) :
    ∃ h, Realizes L h := by
  by_cases hne : ∃ a, L a ≠ []
  · obtain ⟨f, hf⟩ := common_front hi hm ha hne
    have hf' : Front f L := hf
    obtain ⟨t, ht⟩ := exists_history (incident_remainder hi hf') (matched_remainder hm hf')
      (acyclic_remainder ha hf')
    refine ⟨f :: t, ?_⟩
    intro a
    rw [localHistory, List.filter_cons, ← localHistory, ht a]
    exact (decompose hf' a).symm
  · push Not at hne
    exact ⟨[], fun a => (hne a).symm⟩
termination_by ∑ a, (L a).length
decreasing_by exact shorter hf'

theorem realizable_iff [Fintype α] :
    (∃ h, Realizes L h) ↔ Incident L ∧ Matched L ∧ Acyclic L := by
  constructor
  · rintro ⟨h, hl⟩
    exact ⟨incident_of_realizes hl, matched_of_realizes hl, acyclic_of_realizes hl⟩
  · rintro ⟨hi, hm, ha⟩
    exact exists_history hi hm ha

/-- The complete solution set is exactly one equivalence class of lists. -/
theorem one_class [Fintype α] (hi : Incident L) (hm : Matched L) (ha : Acyclic L) :
    ∃ h, ∀ k, Realizes L k ↔ SwapEquiv k h := by
  obtain ⟨h, hh⟩ := exists_history hi hm ha
  refine ⟨h, fun k => ⟨fun hk => uniqueness hk hh, ?_⟩⟩
  exact fun he a => (localHistory_eq_of_swapEquiv a he).trans (hh a)

end RecognitionPhysics.Derivation.Exchange.SharedHistory

