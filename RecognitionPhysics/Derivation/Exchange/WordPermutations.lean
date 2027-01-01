import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.List.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Separating two words by permutations of a finite interval

Label consecutive edges of a path by a target word. For a letter x
compose the adjacent transpositions labelled x from right to left.
The resulting permutation can advance any position at most one step.
Starting at the first position, only the target word can reach the last
position in as few steps as the length of the target.
-/

namespace RecognitionPhysics.Derivation.Exchange.WordPermutations

variable {E : Type*} [DecidableEq E]

def move (x y : E) (i : ℕ) : Equiv.Perm ℕ :=
  if x = y then Equiv.swap i (i+1) else Equiv.refl _

def walk (x : E) : ℕ → List E → Equiv.Perm ℕ
  | _, [] => Equiv.refl _
  | i, y :: w => (walk x (i+1) w).trans (move x y i)

theorem move_outside {x y : E} {i n : ℕ} (h : n ≠ i) (h' : n ≠ i+1) :
    move x y i n = n := by
  unfold move
  split
  · exact Equiv.swap_apply_of_ne_of_ne h h'
  · rfl

theorem untouched (x : E) (w : List E) (i n : ℕ) (h : n < i ∨ i + w.length < n) :
    walk x i w n = n := by
  induction w generalizing i with
  | nil => rfl
  | cons y w ih =>
    rw [walk, Equiv.trans_apply, ih (i+1) (by simp only [List.length_cons] at h; omega)]
    simp only [List.length_cons] at h
    exact move_outside (by omega) (by omega)

theorem upper (x : E) (w : List E) (i n : ℕ) : walk x i w n ≤ n+1 := by
  induction w generalizing i with
  | nil => exact Nat.le_succ n
  | cons y w ih =>
    by_cases hi : n < i
    · rw [untouched _ _ _ _ (.inl hi)]
      omega
    rw [walk, Equiv.trans_apply]
    have hk := ih (i+1)
    by_cases h : walk x (i+1) w n = i
    · rw [h]
      by_cases hxy : x = y <;> simp [move, hxy] <;> omega
    by_cases h' : walk x (i+1) w n = i+1
    · rw [h']
      by_cases hxy : x = y <;> simp [move, hxy] <;> omega
    rw [move_outside h h']
    exact hk

theorem advances (x : E) (u r : List E) (i : ℕ) :
    walk x i (u ++ r) (i + u.length) = i + u.length + 1 ↔ ∃ t, r = x :: t := by
  induction u generalizing i with
  | nil =>
    cases r with
    | nil => simp [walk]
    | cons y r =>
      simp only [List.nil_append, List.length_nil, Nat.add_zero, walk, Equiv.trans_apply]
      rw [untouched _ _ _ _ (.inl (Nat.lt_succ_self i))]
      by_cases h : x = y
      · simp [move, h]
      · simp [move, h, Ne.symm h]
  | cons y u ih =>
    simp only [List.cons_append, List.length_cons, walk, Equiv.trans_apply]
    rw [show i + (u.length+1) = i+1 + u.length by omega]
    let k := i+1+u.length+1
    have hk : move x y i k = k := move_outside (by unfold k; omega) (by unfold k; omega)
    exact ((move x y i).injective.eq_iff' hk).trans (ih (i+1))

def readWord (w u : List E) := u.foldl (fun n x => walk x 0 w n) 0

theorem at_end (w u : List E) :
    readWord w u ≤ u.length ∧ (readWord w u = u.length ↔ ∃ r, w = u ++ r) := by
  induction u using List.reverseRecOn with
  | nil => simp [readWord]
  | append_singleton u x ih =>
    have h : readWord w (u ++ [x]) = walk x 0 w (readWord w u) := by
      simp [readWord]
    rw [h, List.length_append, List.length_singleton]
    have hl := upper x w 0 (readWord w u)
    refine ⟨by omega, ?_⟩
    constructor
    · intro he
      have hp : readWord w u = u.length := by omega
      obtain ⟨r, hr⟩ := ih.2.mp hp
      rw [hp, hr] at he
      obtain ⟨t, rfl⟩ := (advances x u r 0).mp (by simpa using he)
      exact ⟨t, by simpa using hr⟩
    · rintro ⟨r, hr⟩
      have hp : w = u ++ (x :: r) := by simpa using hr
      rw [ih.2.mpr ⟨_, hp⟩, hp]
      simpa using (advances x u (x :: r) 0).mpr ⟨r, rfl⟩

theorem detects (w u : List E) (h : u.length ≤ w.length) :
    readWord w u = w.length ↔ w = u := by
  constructor
  · intro he
    have h' := at_end w u
    obtain ⟨r, rfl⟩ := h'.2.mp (by omega)
    have hr : r.length = 0 := by rw [List.length_append] at he; omega
    simp [List.length_eq_zero_iff.mp hr]
  · rintro rfl
    exact (at_end w w).2.mpr ⟨[], by simp⟩

theorem stays (x : E) (w : List E) (n : Fin (w.length+1)) :
    walk x 0 w n.val < w.length+1 := by
  by_contra! h
  have hh := untouched x w 0 (walk x 0 w n.val) (.inr (by omega))
  have he := (walk x 0 w).injective hh
  omega

/-- Each letter acts reversibly on the finite set of positions. -/
noncomputable def letter (w : List E) (x : E) : Equiv.Perm (Fin (w.length+1)) :=
  Equiv.ofBijective (fun n => ⟨walk x 0 w n.val, stays x w n⟩)
    (Finite.injective_iff_bijective.mp (by
      intro a b he
      apply Fin.ext
      exact (walk x 0 w).injective (congrArg Fin.val he)))

theorem realization (w u : List E) :
    (u.foldl (fun n x => letter w x n) 0).val = readWord w u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, readWord] at *
    exact congrArg (walk x 0 w) ih

end RecognitionPhysics.Derivation.Exchange.WordPermutations
