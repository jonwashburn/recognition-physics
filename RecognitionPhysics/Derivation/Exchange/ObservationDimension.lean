import RecognitionPhysics.Derivation.Exchange.TraceCapacity
import RecognitionPhysics.Derivation.Exchange.UniformUnitary

/-!
# Sharp dimension for exact observation

Give one basis vector to each realizable family of bounded reports.
The event permutations supply the upper bound. Conversely, take one
representative of each family and collect their output vectors into
the columns of a matrix. Its Gram matrix must be the identity.
-/

namespace RecognitionPhysics.Derivation.Exchange.ObservationDimension

open RecognitionPhysics.Exchange.Histories Matrix EventEvolution
open RealizableReports UniformObservation OrthogonalObservation TracePermutation
open TraceCapacity UniformUnitary

variable {α β I : Type*} {n d : ℕ}

theorem orthogonal_bound [Fintype I] (v : I → Fin d → ℂ)
    (hn : ∀ i, star (v i) ⬝ᵥ v i = 1)
    (ho : ∀ i j, i ≠ j → star (v i) ⬝ᵥ v j = 0) : Fintype.card I ≤ d := by
  classical
  let M : Matrix (Fin d) I ℂ := Matrix.of fun t i => v i t
  have he : Mᴴ * M = 1 := by
    ext i j : 1
    rw [Matrix.one_apply]
    change star (v i) ⬝ᵥ v j = _
    by_cases h : i = j
    · rw [h, if_pos rfl, hn]
    · rw [if_neg h, ho _ _ h]
  have hr := (Matrix.rank_mul_le_right Mᴴ M).trans M.rank_le_card_height
  rw [he, Matrix.rank_one, Fintype.card_fin] at hr
  exact hr

variable [DecidableEq α] [Finite α] [Finite β]

theorem attained (α β : Type*) [DecidableEq α] [Finite α] [Finite β] (n : ℕ) :
    HasObserver α β n (Nat.card (Trace α β n)) := by
  letI : Finite (Trace α β n) := finite_trace n
  letI := Fintype.ofFinite (Trace α β n)
  rw [Nat.card_eq_fintype_card]
  exact of_permutations n _ (Fintype.equivFin _) (perm n) (initial α β n)
    (perm_commutes n) (fun _ _ hh hk => exact_state hh hk)

theorem lower (h : HasObserver α β n d) : Nat.card (Trace α β n) ≤ d := by
  letI : Finite (Trace α β n) := finite_trace n
  letI := Fintype.ofFinite (Trace α β n)
  rw [Nat.card_eq_fintype_card]
  obtain ⟨P,v,_,_,_,hn,ho⟩ := h
  apply orthogonal_bound (fun x : Trace α β n => evolve (run P) (representative x) v)
    (fun _ => hn _)
  intro x y hxy
  exact (ho _ _ (bounded_rep x) (bounded_rep y)).mpr (mt (rep_eq x y).mp hxy)

theorem minimum (α β : Type*) [DecidableEq α] [Finite α] [Finite β] (n : ℕ) :
    IsLeast {d : ℕ | HasObserver α β n d} (Nat.card (Trace α β n)) :=
  ⟨attained α β n, fun _ h => lower h⟩

omit [Finite α] [Finite β] in
theorem repeated (e : Event α β) (h : HasObserver α β n d) : n + 1 ≤ d := by
  obtain ⟨P,v,_,_,_,hn,ho⟩ := h
  let w (i : Fin (n+1)) := List.replicate i.val e
  have hb (i : Fin (n+1)) : Bounded n (w i) :=
    bounded_of_length (by simpa [w] using Nat.le_of_lt_succ i.isLt)
  rw [← Fintype.card_fin (n+1)]
  apply orthogonal_bound (fun i => evolve (run P) (w i) v) (fun _ => hn _)
  intro i j hij
  apply (ho _ _ (hb i) (hb j)).mpr
  intro hh
  have he := congrArg List.length (localHistory_eq_of_swapEquiv e.src hh)
  apply hij
  exact Fin.ext (by simpa [w, localHistory, touches_src] using he)

omit [Finite α] [Finite β] in
theorem fixed_dimension_fails (e : Event α β) (d : ℕ) : ¬ HasObserver α β d d :=
  fun h => Nat.not_succ_le_self d (repeated e h)

end RecognitionPhysics.Derivation.Exchange.ObservationDimension
