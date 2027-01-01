import RecognitionPhysics.Exchange.Walks
import RecognitionPhysics.Exchange.Traces

/-!
# Closed walk traces in dimension two

A letter in the trace criterion is now the product of an entire closed walk
or of its reverse. The bound of three letters leaves the length of each
walk unrestricted.
-/

namespace RecognitionPhysics.Exchange.Walks

open Matrix RecognitionPhysics.Exchange.Traces

variable {α ι : Type*} {L : Graph α ι} {o : α}

/-- In dimension two, normalized traces of closed walks based at one vertex
classify assignments under the same reachability hypothesis as the matrix criterion. -/
theorem equivalent_iff_closedWalkTraces {A : ι → Mat2}
    (hc : ∀ a, ∃ p : Walk L o a, IsUnit (p.product A)) (A' : ι → Mat2) :
    Equivalent L A A' ↔ ∀ c : Walk L o o, halfTrace (c.product A) = halfTrace (c.product A') := by
  rw [equivalent_iff_closedWalks L o hc A']
  constructor
  · rintro ⟨U, hU, h⟩ c
    rw [h, halfTrace_conjugation hU]
  · intro h
    have hl : ∀ (B : ι → Mat2) (x : Walk L o o × Bool),
        letter (fun c : Walk L o o => c.product B) x = (bif x.2 then x.1.rev else x.1).product B := by
      rintro B ⟨c, b⟩
      cases b
      · rfl
      · simp [letter, Walk.product_rev]
    refine (unitary_iff_traces (fun c : Walk L o o => c.product A) (fun c => c.product A')).mpr
      ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩
    · rw [hl, hl]
      exact h _
    · rw [hl, hl, hl, hl, ← Walk.product_andThen, ← Walk.product_andThen]
      exact h _
    · rw [hl, hl, hl, hl, hl, hl, ← Walk.product_andThen, ← Walk.product_andThen,
        ← Walk.product_andThen, ← Walk.product_andThen]
      exact h _

/-- Two routes can be compared by three closed walks without any invertibility assumption. -/
theorem route_distance {a b : α} (A : ι → Mat2) (p q : Walk L a b) :
    frobeniusSq (p.product A - q.product A) / 2 =
      (halfTrace ((p.andThen p.rev).product A)).re +
      (halfTrace ((q.andThen q.rev).product A)).re -
      2 * (halfTrace ((p.andThen q.rev).product A)).re := by
  simp only [Walk.product_andThen, Walk.product_rev]
  exact distance_identity _ _

/-- Only the two path products need to be unitary for the mixed trace to suffice. -/
theorem routes_eq_iff {a b : α} (A : ι → Mat2) (p q : Walk L a b)
    (hp : (p.product A)ᴴ * p.product A = 1) (hq : (q.product A)ᴴ * q.product A = 1) :
    p.product A = q.product A ↔ halfTrace ((p.andThen q.rev).product A) = 1 := by
  rw [Walk.product_andThen, Walk.product_rev]
  exact eq_iff_mixed_trace hp hq

end RecognitionPhysics.Exchange.Walks
