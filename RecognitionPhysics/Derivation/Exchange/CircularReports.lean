import RecognitionPhysics.Derivation.Exchange.SharedHistory

/-!
# Three participants with consistent pairs and no common history

Each pair shares exactly one event. Alice puts CA before AB, Bob puts
AB before BC, and Carol puts BC before CA. No ordering realizes all three.
-/

namespace RecognitionPhysics.Derivation.Exchange.CircularReports

open RecognitionPhysics.Exchange.Histories LocalOrder SharedHistory

section

variable {α β : Type*} [DecidableEq α]

/-- The participants even agree on the ordered lists shared by each pair. -/
def PairAgreement (L : α → List (Event α β)) : Prop :=
  ∀ a b, localHistory b (L a) = localHistory a (L b)

theorem pair_agreement_of_realizes {L : α → List (Event α β)} {h}
    (hl : Realizes L h) : PairAgreement L := by
  intro a b
  rw [← hl a, ← hl b]
  exact List.filter_comm _ _ _

theorem matched_of_agreement [DecidableEq (Event α β)] {L : α → List (Event α β)}
    (h : PairAgreement L) : Matched L := by
  intro e
  have h' := congrArg (List.count e) (h e.src e.dst)
  rwa [localHistory, localHistory, List.count_filter (touches_dst e),
    List.count_filter (touches_src e)] at h'

end

abbrev Report := Event (Fin 3) Unit

def ab : Report := ⟨0, 1, by decide, ()⟩
def bc : Report := ⟨1, 2, by decide, ()⟩
def ca : Report := ⟨2, 0, by decide, ()⟩

def triangle : Fin 3 → List Report := ![[ca, ab], [ab, bc], [bc, ca]]

theorem incident : Incident triangle := by
  intro a
  fin_cases a <;> simp [triangle, touches, ab, bc, ca]

theorem pair_agreement : PairAgreement triangle := by
  intro a b
  fin_cases a <;> fin_cases b <;> rfl

theorem no_common_history : ¬ ∃ h, Realizes triangle h := by
  rintro ⟨h, hh⟩
  classical
  have front := CommonFront.common_front incident (matched_of_agreement pair_agreement)
    (acyclic_of_realizes hh) ⟨0, by simp [triangle]⟩
  obtain ⟨e, hfront⟩ := front
  obtain ⟨u, hu⟩ := hfront _ (touches_src e)
  have contradiction : ∀ i, ∀ t, triangle i = e :: t → e.dst = i := by
    intro i t ht
    fin_cases i <;> simp [triangle] at ht <;> rw [← ht.1] <;> rfl
  exact e.distinct (contradiction e.src u hu).symm

theorem pair_agreement_insufficient :
    ∃ L : Fin 3 → List Report, Incident L ∧ PairAgreement L ∧ ¬ ∃ h, Realizes L h :=
  ⟨triangle, incident, pair_agreement, no_common_history⟩

end RecognitionPhysics.Derivation.Exchange.CircularReports

