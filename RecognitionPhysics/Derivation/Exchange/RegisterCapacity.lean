import RecognitionPhysics.Derivation.Exchange.WordRegister

/-!
# Exact capacity for local records

With q possible letters, every word of length at most n can be recovered
using one reversible action per letter on precisely 1 + q + ... + q^n
states. Even a code that need not be reversible requires at least this
many states. The empty alphabet is allowed.
-/

namespace RecognitionPhysics.Derivation.Exchange.RegisterCapacity

open WordRegister
open scoped BigOperators

variable {E X : Type*} {n : ℕ}

theorem capacity_sum (q n : ℕ) : capacity q n = ∑ i ∈ Finset.range (n+1), q^i := by
  induction n with
  | zero => simp [capacity]
  | succ n ih =>
    rw [capacity, ih, Finset.sum_range_succ' (fun i => q^i) (n+1), Finset.mul_sum]
    simp only [pow_succ', pow_zero, add_comm 1]

theorem exact_cost (E : Type*) [Finite E] (n : ℕ) :
    Nat.card (Word E n) = ∑ i ∈ Finset.range (n+1), Nat.card E ^ i :=
  (word_card E n).trans (capacity_sum _ _)

theorem lower [Finite E] [Finite X] (code : List E → X)
    (h : ∀ u v : List E, u.length ≤ n → v.length ≤ n → code u = code v → u = v) :
    capacity (Nat.card E) n ≤ Nat.card X := by
  haveI := word_finite E n
  rw [← word_card E n]
  exact Nat.card_le_card_of_injective (fun u : Word E n => code u.val)
    (fun u v he => Subtype.ext (h _ _ u.property v.property he))

section
variable [Finite E] [DecidableEq E]

noncomputable def read (n : ℕ) (l : List E) : Word E n :=
  l.foldl (fun w e => step n e w) (empty E n)

theorem record (l : List E) (h : l.length ≤ n) : (read n l).val = l.reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x ih =>
    have hb : u.length < n := by simpa using h
    have hu := ih hb.le
    have hv : (read n u).val.length < n := by simpa [hu] using hb
    have ha : read n (u ++ [x]) = step n x (read n u) := by simp [read]
    rw [ha, step_val x _ hv, hu, List.reverse_append, List.reverse_singleton, List.singleton_append]

theorem faithful (u v : List E) (hu : u.length ≤ n) (hv : v.length ≤ n) :
    read n u = read n v ↔ u = v := by
  constructor
  · intro h
    apply List.reverse_injective
    rw [← record u hu, ← record v hv, h]
  · exact fun h => congrArg (read n) h

theorem every_state (w : Word E n) :
    ∃ u : List E, u.length ≤ n ∧ read n u = w := by
  have h : w.val.reverse.length ≤ n := by simpa using w.property
  exact ⟨w.val.reverse, h, Subtype.ext (by rw [record _ h, List.reverse_reverse])⟩

theorem full_cycle (e : E) (n : ℕ) : read n (List.replicate (n+1) e) = empty E n := by
  have tr (k : ℕ) : trim e (List.replicate k e) = [] := by
    induction k with
    | zero => simp [trim]
    | succ k ih => simp [List.replicate_succ, trim, ih]
  have h : (read n (List.replicate n e)).val = List.replicate n e := by
    rw [record _ (by simp), List.reverse_replicate]
  have ha : read n (List.replicate (n+1) e) = step n e (read n (List.replicate n e)) := by
    rw [List.replicate_succ']
    simp [read]
  rw [ha]
  apply Subtype.ext
  change (advance e (read n (List.replicate n e))).val = []
  rw [advance, dif_neg (by simp [h])]
  change trim e _ = []
  rw [h, tr]

end

theorem no_finite_code (e : E) [Finite X] (code : List E → X) :
    ∃ i j : ℕ, i < j ∧ code (List.replicate i e) = code (List.replicate j e) := by
  by_contra! h
  have hi : Function.Injective (fun i : ℕ => code (List.replicate i e)) := by
    intro i j he
    rcases lt_trichotomy i j with hl | heq | hg
    · exact (h _ _ hl he).elim
    · exact heq
    · exact (h _ _ hg he.symm).elim
  haveI : Finite ℕ := Finite.of_injective _ hi
  exact not_finite ℕ

end RecognitionPhysics.Derivation.Exchange.RegisterCapacity
