import Mathlib

/-!
# A finite reversible register for bounded words

The states are the words of length at most n. Store the newest letter
first. For a fixed letter, prepending that letter forms disjoint paths.
At a full word we close the path by removing its initial run of this
letter. No overflow occurs while the input stays within the bound.
-/

namespace RecognitionPhysics.Derivation.Exchange.WordRegister

variable {E : Type*} {n : ℕ}

abbrev Word (E : Type*) (n : ℕ) := { u : List E // u.length ≤ n }

def empty (E : Type*) (n : ℕ) : Word E n := ⟨[], by simp⟩

def splitWord (E : Type*) (n : ℕ) : Word E (n+1) ≃ Option (E × Word E n) where
  toFun
    | ⟨[], _⟩ => none
    | ⟨e :: u, h⟩ => some (e, ⟨u, Nat.le_of_succ_le_succ h⟩)
  invFun
    | none => empty E (n+1)
    | some (e, w) => ⟨e :: w.val, Nat.succ_le_succ w.property⟩
  left_inv := by rintro ⟨_ | ⟨e,w⟩, h⟩ <;> rfl
  right_inv := by rintro (_ | ⟨e, ⟨w,h⟩⟩) <;> rfl

theorem zero_eq (u : Word E 0) : u = empty E 0 :=
  Subtype.ext (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero u.property))

theorem word_finite (E : Type*) [Finite E] (n : ℕ) : Finite (Word E n) := by
  induction n with
  | zero =>
    exact Finite.of_injective (fun _ => ()) fun u v _ =>
      (zero_eq u).trans (zero_eq v).symm
  | succ n ih =>
    letI := ih
    exact Finite.of_equiv _ (splitWord E n).symm

def capacity (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => 1 + q * capacity q k

theorem word_card (E : Type*) [Finite E] (n : ℕ) :
    Nat.card (Word E n) = capacity (Nat.card E) n := by
  induction n with
  | zero =>
    letI : Unique (Word E 0) := { default := empty E 0, uniq := zero_eq }
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  | succ n ih =>
    haveI := word_finite E n
    rw [Nat.card_congr (splitWord E n), capacity]
    letI := Fintype.ofFinite E
    letI := Fintype.ofFinite (Word E n)
    rw [← ih, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_prod,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, add_comm]

section
variable [DecidableEq E]

def trim (e : E) : List E → List E
  | [] => []
  | x :: xs => if x = e then trim e xs else x :: xs

theorem trim_bound (e : E) (u : List E) : (trim e u).length ≤ u.length := by
  induction u with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [trim]
    split
    · exact ih.trans (Nat.le_succ _)
    · exact le_rfl

theorem trim_ne (e : E) (u v : List E) : trim e u ≠ e :: v := by
  induction u with
  | nil => simp [trim]
  | cons x xs ih =>
    by_cases h : x = e <;> simp [trim, h, ih]

theorem recover (e : E) (u : List E) :
    List.replicate (u.length - (trim e u).length) e ++ trim e u = u := by
  induction u with
  | nil => simp [trim]
  | cons x xs ih =>
    by_cases h : x = e
    · subst x
      have ht := trim_bound e xs
      rw [trim, if_pos rfl, List.length_cons,
        show xs.length + 1 - (trim e xs).length = xs.length - (trim e xs).length + 1 by omega,
        List.replicate_succ, List.cons_append, ih]
    · simp [trim, h]

def advance (e : E) (u : Word E n) : Word E n :=
  if h : u.val.length < n then ⟨e :: u.val, h⟩
  else ⟨trim e u.val, (trim_bound _ _).trans u.property⟩

theorem injective (e : E) : Function.Injective (advance (n := n) e) := by
  intro u v h
  have hu := u.property
  have hv := v.property
  apply Subtype.ext
  replace h := congrArg Subtype.val h
  unfold advance at h
  split at h <;> split at h
  · exact (List.cons.inj h).2
  · exact (trim_ne _ _ _ h.symm).elim
  · exact (trim_ne _ _ _ h).elim
  · change trim e u.val = trim e v.val at h
    have hl : u.val.length = v.val.length := by omega
    have ha := recover e u.val
    rw [hl, h, recover] at ha
    exact ha.symm

noncomputable def step [Finite E] (n : ℕ) (e : E) : Equiv.Perm (Word E n) :=
  haveI := word_finite E n
  Equiv.ofBijective (advance e) (Finite.injective_iff_bijective.mp (injective e))

theorem step_val [Finite E] (e : E) (u : Word E n) (h : u.val.length < n) :
    (step n e u).val = e :: u.val := by
  change (advance e u).val = _
  rw [advance, dif_pos h]

end
end RecognitionPhysics.Derivation.Exchange.WordRegister
