import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapRay

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapIntervals

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay

def Between (l u : Gaps) (s : SquaredSpectrum) : Prop :=
  ∀ i j, l i j ≤ gap s i j ∧ gap s i j ≤ u i j

def Respects (b : Gaps) (s : SquaredSpectrum) : Prop := ∀ i j, b i j ≤ s i - s j

def bounds (l u : Gaps) : Gaps := fun i j =>
  let a := max (l i j) (-u j i)
  if i = j then max 0 a else a

theorem between_iff (l u : Gaps) (s : SquaredSpectrum) :
    Between l u s ↔ Respects (bounds l u) s := by
  constructor
  · intro h i j
    have hi := (h i j).1
    have hj := (h j i).2
    unfold gap at hi hj
    have ha : max (l i j) (-u j i) ≤ s i - s j := max_le hi (by linarith only [hj])
    unfold bounds
    split_ifs with e
    · exact max_le (by rw [e, sub_self]) ha
    · exact ha
  · intro h i j
    have lower (p q : Fin 3) : max (l p q) (-u q p) ≤ s p - s q := by
      refine le_trans ?_ (h p q)
      unfold bounds
      split_ifs
      · exact le_max_right _ _
      · exact le_rfl
    exact ⟨(max_le_iff.mp (lower i j)).1, by
      unfold gap
      linarith only [(max_le_iff.mp (lower j i)).2]⟩

/-- Include all lower bounds obtained by passing through index k. -/
def step (b : Gaps) (k : Fin 3) : Gaps := fun i j => max (b i j) (b i k + b k j)

def closeBounds (l u : Gaps) := step (step (step (bounds l u) 0) 1) 2

theorem respects_step (b : Gaps) (k : Fin 3) (s : SquaredSpectrum) :
    Respects (step b k) s ↔ Respects b s := by
  constructor
  · exact fun h i j => (max_le_iff.mp (h i j)).1
  · exact fun h i j => max_le (h i j) (by linarith only [h i k, h k j])

theorem close_iff (l u : Gaps) (s : SquaredSpectrum) :
    Between l u s ↔ Respects (closeBounds l u) s := by
  rw [between_iff, closeBounds, respects_step, respects_step, respects_step]

def Via (b : Gaps) (k : Fin 3) : Prop := ∀ i j, b i k + b k j ≤ b i j

theorem via_self {b : Gaps} {k : Fin 3} (hk : b k k ≤ 0) : Via (step b k) k := by
  intro i j
  have hl : step b k i k = b i k := max_eq_left (by linarith only [hk])
  have hr : step b k k j = b k j := max_eq_left (by linarith only [hk])
  rw [hl, hr]
  exact le_max_right _ _

theorem via_preserved {b : Gaps} {k t : Fin 3} (hk : b k k ≤ 0) (h : Via b t) :
    Via (step b k) t := by
  intro i j
  have hl : b i j ≤ step b k i j := le_max_left _ _
  have hr : b i k + b k j ≤ step b k i j := le_max_right _ _
  have ha : step b k i t = b i t ∨ step b k i t = b i k + b k t := max_choice _ _
  have hb : step b k t j = b t j ∨ step b k t j = b t k + b k j := max_choice _ _
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
  · exact (h _ _).trans hl
  · linarith only [hr, h i k]
  · linarith only [hr, h k j]
  · linarith only [hr, h k k, hk]

def ClosedBounds (b : Gaps) : Prop := (∀ i, b i i = 0) ∧ ∀ k, Via b k

def NoConflict (l u : Gaps) : Prop := ∀ i, closeBounds l u i i ≤ 0

theorem no_conflict {l u : Gaps} {s : SquaredSpectrum} (h : Between l u s) :
    NoConflict l u := by
  intro i
  simpa only [sub_self] using (close_iff l u s).mp h i i

theorem closed_of_no_conflict {l u : Gaps} (hd : NoConflict l u) :
    ClosedBounds (closeBounds l u) := by
  let a := bounds l u
  let b := step a 0
  let c := step b 1
  have hc (i : Fin 3) : c i i ≤ 0 := le_trans (le_max_left _ _) (hd i)
  have hb (i : Fin 3) : b i i ≤ 0 := le_trans (le_max_left _ _) (hc i)
  have ha (i : Fin 3) : a i i ≤ 0 := le_trans (le_max_left _ _) (hb i)
  constructor
  · intro i
    have h0 : 0 ≤ a i i := by simp [a, bounds]
    have h1 : 0 ≤ b i i := h0.trans (le_max_left _ _)
    have h2 : 0 ≤ c i i := h1.trans (le_max_left _ _)
    exact le_antisymm (hd i) (h2.trans (le_max_left _ _))
  · intro k
    fin_cases k
    · exact via_preserved (hc 2) (via_preserved (hb 1) (via_self (ha 0)))
    · exact via_preserved (hc 2) (via_self (hb 1))
    · exact via_self (hc 2)

def leastSquares (b : Gaps) : SquaredSpectrum := fun i => -minimum (fun j => -b i j)

theorem bound_le (b : Gaps) (i j : Fin 3) : b i j ≤ leastSquares b i :=
  le_neg.mpr (minimum_le (fun k => -b i k) j)

theorem least_attained (b : Gaps) (i : Fin 3) : ∃ j, leastSquares b i = b i j := by
  obtain ⟨j, h⟩ := exists_minimum (fun k => -b i k)
  exact ⟨j, by unfold leastSquares; rw [← h, neg_neg]⟩

def Allowed (b : Gaps) (s : SquaredSpectrum) : Prop := (∀ i, 0 ≤ s i) ∧ Respects b s

theorem least_allowed {b : Gaps} (hb : ClosedBounds b) : Allowed b (leastSquares b) := by
  constructor
  · exact fun i => (hb.1 i).ge.trans (bound_le b i i)
  · intro i j
    obtain ⟨k, h⟩ := least_attained b j
    rw [h]
    exact le_sub_iff_add_le.mpr ((hb.2 j i k).trans (bound_le b i k))

theorem least_le {b : Gaps} {s : SquaredSpectrum} (h : Allowed b s) : leastSquares b ≤ s := by
  intro i
  obtain ⟨j, he⟩ := least_attained b i
  rw [he]
  exact (h.2 i j).trans (sub_le_self _ (h.1 j))

theorem interval_gaps_iff (l u : Gaps) :
    (∃ s, (∀ i, 0 ≤ s i) ∧ Between l u s) ↔ NoConflict l u := by
  constructor
  · exact fun ⟨_, _, h⟩ => no_conflict h
  · intro h
    have hp := least_allowed (closed_of_no_conflict h)
    exact ⟨_, hp.1, (close_iff _ _ _).mpr hp.2⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapIntervals
