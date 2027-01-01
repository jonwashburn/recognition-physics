import Mathlib
import RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace ArithmeticFromLogic

open RecognitionPhysics.Derivation.Foundation.LogicAsFunctionalEquation

inductive LogicNat : Type
  | identity : LogicNat
  | step     : LogicNat → LogicNat
  deriving DecidableEq, Repr

namespace LogicNat

@[simp] def zero : LogicNat := .identity

@[simp] def succ (n : LogicNat) : LogicNat := .step n

theorem zero_ne_succ (n : LogicNat) : zero ≠ succ n := by
  intro h; cases h

theorem succ_ne_zero (n : LogicNat) : succ n ≠ zero := by
  intro h; cases h

theorem succ_injective : Function.Injective succ := by
  intro a b h
  cases h
  rfl

theorem induction
    {motive : LogicNat → Prop}
    (h0 : motive zero)
    (hs : ∀ n, motive n → motive (succ n)) :
    ∀ n, motive n := by
  intro n
  induction n with
  | identity => exact h0
  | step n ih => exact hs n ih

def add : LogicNat → LogicNat → LogicNat
  | n, .identity => n
  | n, .step m   => .step (add n m)

instance : Add LogicNat := ⟨add⟩
instance : Zero LogicNat := ⟨zero⟩
instance : One LogicNat := ⟨succ zero⟩

@[simp] theorem add_def (n m : LogicNat) : n + m = add n m := rfl
@[simp] theorem zero_def : (0 : LogicNat) = zero := rfl
@[simp] theorem one_def : (1 : LogicNat) = succ zero := rfl

@[simp] theorem add_zero (n : LogicNat) : n + zero = n := rfl

@[simp] theorem add_succ (n m : LogicNat) : n + succ m = succ (n + m) := rfl

theorem zero_add (n : LogicNat) : zero + n = n := by
  induction n with
  | identity => rfl
  | step n ih =>
    show zero + succ n = succ n
    rw [add_succ, ih]

theorem succ_add (n m : LogicNat) : succ n + m = succ (n + m) := by
  induction m with
  | identity => rfl
  | step m ih =>
    show succ n + succ m = succ (n + succ m)
    rw [add_succ, add_succ, ih]

theorem add_assoc (a b c : LogicNat) : (a + b) + c = a + (b + c) := by
  induction c with
  | identity => rfl
  | step c ih =>
    show (a + b) + succ c = a + (b + succ c)
    rw [add_succ, add_succ, add_succ, ih]

theorem add_comm (a b : LogicNat) : a + b = b + a := by
  induction b with
  | identity =>
    show a + zero = zero + a
    rw [add_zero, zero_add]
  | step b ih =>
    show a + succ b = succ b + a
    rw [add_succ, succ_add, ih]

def mul : LogicNat → LogicNat → LogicNat
  | _, .identity => zero
  | n, .step m   => mul n m + n

instance : Mul LogicNat := ⟨mul⟩

@[simp] theorem mul_def (n m : LogicNat) : n * m = mul n m := rfl

@[simp] theorem mul_zero (n : LogicNat) : n * zero = zero := rfl

@[simp] theorem mul_succ (n m : LogicNat) : n * succ m = n * m + n := rfl

theorem zero_mul (n : LogicNat) : zero * n = zero := by
  induction n with
  | identity => rfl
  | step n ih =>
    show zero * succ n = zero
    rw [mul_succ, ih, zero_add]

theorem mul_one (n : LogicNat) : n * succ zero = n := by
  show n * succ zero = n
  rw [mul_succ, mul_zero, zero_add]

theorem one_mul (n : LogicNat) : succ zero * n = n := by
  induction n with
  | identity => rfl
  | step n ih =>
    show succ zero * succ n = succ n
    rw [mul_succ, ih]
    show n + succ zero = succ n
    rw [add_succ, add_zero]

theorem mul_add (a b c : LogicNat) : a * (b + c) = a * b + a * c := by
  induction c with
  | identity =>
    show a * (b + zero) = a * b + a * zero
    rw [add_zero, mul_zero, add_zero]
  | step c ih =>
    show a * (b + succ c) = a * b + a * succ c
    rw [add_succ, mul_succ, mul_succ, ih, add_assoc]

def toNat : LogicNat → Nat
  | .identity => 0
  | .step n   => Nat.succ (toNat n)

def fromNat : Nat → LogicNat
  | 0          => .identity
  | Nat.succ n => .step (fromNat n)

@[simp] theorem toNat_zero : toNat zero = 0 := rfl
@[simp] theorem toNat_succ (n : LogicNat) : toNat (succ n) = Nat.succ (toNat n) := rfl
@[simp] theorem fromNat_zero : fromNat 0 = zero := rfl
@[simp] theorem fromNat_succ (n : Nat) : fromNat (Nat.succ n) = succ (fromNat n) := rfl

theorem fromNat_toNat : ∀ n : LogicNat, fromNat (toNat n) = n := by
  intro n
  induction n with
  | identity => rfl
  | step n ih =>
    show fromNat (toNat (succ n)) = succ n
    rw [toNat_succ, fromNat_succ, ih]

theorem toNat_fromNat : ∀ n : Nat, toNat (fromNat n) = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show toNat (fromNat (Nat.succ n)) = Nat.succ n
    rw [fromNat_succ, toNat_succ, ih]

def equivNat : LogicNat ≃ Nat where
  toFun := toNat
  invFun := fromNat
  left_inv := fromNat_toNat
  right_inv := toNat_fromNat

theorem toNat_add (a b : LogicNat) :
    toNat (a + b) = toNat a + toNat b := by
  induction b with
  | identity =>
    show toNat (a + zero) = toNat a + toNat zero
    rw [add_zero, toNat_zero, Nat.add_zero]
  | step b ih =>
    show toNat (a + succ b) = toNat a + toNat (succ b)
    rw [add_succ, toNat_succ, toNat_succ, ih, Nat.add_succ]

theorem toNat_mul (a b : LogicNat) :
    toNat (a * b) = toNat a * toNat b := by
  induction b with
  | identity =>
    show toNat (a * zero) = toNat a * toNat zero
    rw [mul_zero, toNat_zero, Nat.mul_zero]
  | step b ih =>
    show toNat (a * succ b) = toNat a * toNat (succ b)
    rw [mul_succ, toNat_succ, toNat_add, ih, Nat.mul_succ]

theorem add_left_cancel {a b c : LogicNat} (h : a + b = a + c) : b = c := by
  have hcast := congrArg toNat h
  rw [toNat_add, toNat_add] at hcast
  have hnat : toNat b = toNat c := by omega
  have := congrArg fromNat hnat
  rw [fromNat_toNat, fromNat_toNat] at this
  exact this

theorem add_right_cancel {a b c : LogicNat} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem eq_iff_toNat_eq {a b : LogicNat} : a = b ↔ toNat a = toNat b := by
  constructor
  · exact congrArg toNat
  · intro h
    have := congrArg fromNat h
    rw [fromNat_toNat, fromNat_toNat] at this
    exact this

def le (n m : LogicNat) : Prop := ∃ k : LogicNat, n + k = m

def lt (n m : LogicNat) : Prop := ∃ k : LogicNat, n + succ k = m

instance : LE LogicNat := ⟨le⟩
instance : LT LogicNat := ⟨lt⟩

@[simp] theorem le_def (n m : LogicNat) : n ≤ m ↔ ∃ k, n + k = m := Iff.rfl
@[simp] theorem lt_def (n m : LogicNat) : n < m ↔ ∃ k, n + succ k = m := Iff.rfl

theorem le_refl (n : LogicNat) : n ≤ n := ⟨zero, add_zero n⟩

theorem zero_le (n : LogicNat) : zero ≤ n := ⟨n, zero_add n⟩

theorem le_trans {a b c : LogicNat} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  obtain ⟨k1, hk1⟩ := hab
  obtain ⟨k2, hk2⟩ := hbc
  refine ⟨k1 + k2, ?_⟩
  rw [← add_assoc, hk1, hk2]

theorem le_succ (n : LogicNat) : n ≤ succ n := ⟨succ zero, by
  show n + succ zero = succ n
  rw [add_succ, add_zero]⟩

theorem succ_le_succ {a b : LogicNat} (h : a ≤ b) : succ a ≤ succ b := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  show succ a + k = succ b
  rw [succ_add, hk]

theorem lt_iff_succ_le {n m : LogicNat} : n < m ↔ succ n ≤ m := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    show succ n + k = m
    rw [succ_add]
    show succ (n + k) = m
    rw [← add_succ]

    exact hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    show n + succ k = m
    rw [add_succ]
    show succ (n + k) = m
    rw [← succ_add]
    exact hk

theorem lt_irrefl (n : LogicNat) : ¬ n < n := by
  rintro ⟨k, hk⟩

  have := congrArg toNat hk
  rw [toNat_add, toNat_succ] at this

  omega

theorem lt_trans {a b c : LogicNat} (hab : a < b) (hbc : b < c) : a < c := by
  rw [lt_iff_succ_le] at hab hbc ⊢
  exact le_trans hab (le_trans (le_succ b) hbc)

theorem zero_lt_succ (n : LogicNat) : zero < succ n :=
  ⟨n, by show zero + succ n = succ n; rw [zero_add]⟩

theorem lt_iff_le_and_ne {a b : LogicNat} : a < b ↔ a ≤ b ∧ a ≠ b := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨⟨succ k, hk⟩, ?_⟩
    intro hab
    rw [hab] at hk

    have := congrArg toNat hk
    rw [toNat_add, toNat_succ] at this
    omega
  · rintro ⟨⟨k, hk⟩, hne⟩

    cases k with
    | identity =>
      exfalso
      apply hne
      simpa using hk
    | step k' => exact ⟨k', hk⟩

theorem le_antisymm {a b : LogicNat} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  obtain ⟨k1, hk1⟩ := hab
  obtain ⟨k2, hk2⟩ := hba
  have h1 := congrArg toNat hk1
  have h2 := congrArg toNat hk2
  rw [toNat_add] at h1 h2

  have hnat : toNat a = toNat b := by omega

  have := congrArg fromNat hnat
  rw [fromNat_toNat, fromNat_toNat] at this
  exact this

instance : Preorder LogicNat where
  le := le
  lt := lt
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  lt_iff_le_not_ge := by
    intro a b

    show lt a b ↔ le a b ∧ ¬ le b a
    have hiff : lt a b ↔ le a b ∧ a ≠ b := lt_iff_le_and_ne
    rw [hiff]
    constructor
    · rintro ⟨hab, hne⟩
      refine ⟨hab, ?_⟩
      intro hba
      exact hne (le_antisymm hab hba)
    · rintro ⟨hab, hnba⟩
      refine ⟨hab, ?_⟩
      intro habeq
      exact hnba (habeq ▸ le_refl b)

instance : PartialOrder LogicNat where
  __ := (inferInstance : Preorder LogicNat)
  le_antisymm := fun _ _ => le_antisymm

theorem toNat_le (a b : LogicNat) : a ≤ b ↔ toNat a ≤ toNat b := by
  constructor
  · rintro ⟨k, hk⟩
    have := congrArg toNat hk
    rw [toNat_add] at this
    omega
  · intro h
    refine ⟨fromNat (toNat b - toNat a), ?_⟩
    have hroundtrip : ∀ n : LogicNat, fromNat (toNat n) = n := fromNat_toNat

    have hadd : toNat (a + fromNat (toNat b - toNat a)) = toNat b := by
      rw [toNat_add, toNat_fromNat]
      omega

    have : a + fromNat (toNat b - toNat a) = b := by
      have h1 := congrArg fromNat hadd
      rw [hroundtrip, hroundtrip] at h1
      exact h1
    exact this

theorem toNat_lt (a b : LogicNat) : a < b ↔ toNat a < toNat b := by
  rw [lt_iff_succ_le, toNat_le]
  constructor
  · intro h
    rw [toNat_succ] at h
    omega
  · intro h
    rw [toNat_succ]
    omega

instance : LinearOrder LogicNat where
  __ := (inferInstance : PartialOrder LogicNat)
  le_total := fun a b => by
    rcases Nat.le_total (toNat a) (toNat b) with h | h
    · left
      exact (toNat_le a b).mpr h
    · right
      exact (toNat_le b a).mpr h
  toDecidableLE := fun a b =>
    decidable_of_iff (toNat a ≤ toNat b) (toNat_le a b).symm
  toDecidableEq := inferInstance

instance : WellFoundedLT LogicNat where
  wf := by
    have hNat : WellFounded (fun a b : LogicNat => toNat a < toNat b) :=
      InvImage.wf toNat (Nat.lt_wfRel.wf)
    apply Subrelation.wf (h₁ := ?_) hNat
    intro a b h
    exact (toNat_lt a b).mp h

end LogicNat

structure Generator where
  value      : ℝ
  pos        : 0 < value
  nontrivial : value ≠ 1

noncomputable def generatorOfLawsOfLogic
    {C : ComparisonOperator} (hLaws : SatisfiesLawsOfLogic C) : Generator :=
  let x := Classical.choose hLaws.non_trivial
  have hx : 0 < x ∧ derivedCost C x ≠ 0 := Classical.choose_spec hLaws.non_trivial
  { value      := x
    pos        := hx.1
    nontrivial := by
      intro hx_eq_one
      apply hx.2
      show derivedCost C x = 0
      rw [hx_eq_one]
      show C 1 1 = 0
      exact hLaws.identity 1 one_pos }

def embed (γ : Generator) : LogicNat → ℝ
  | .identity => 1
  | .step n   => γ.value * embed γ n

@[simp] theorem embed_zero (γ : Generator) : embed γ LogicNat.zero = 1 := rfl

@[simp] theorem embed_succ (γ : Generator) (n : LogicNat) :
    embed γ (LogicNat.succ n) = γ.value * embed γ n := rfl

theorem embed_pos (γ : Generator) (n : LogicNat) : 0 < embed γ n := by
  induction n with
  | identity => exact one_pos
  | step n ih =>
    show 0 < γ.value * embed γ n
    exact mul_pos γ.pos ih

theorem embed_add (γ : Generator) (a b : LogicNat) :
    embed γ (a + b) = embed γ a * embed γ b := by
  induction b with
  | identity =>
    show embed γ (a + LogicNat.zero) = embed γ a * embed γ LogicNat.zero
    rw [LogicNat.add_zero, embed_zero, mul_one]
  | step b ih =>
    show embed γ (a + LogicNat.succ b) = embed γ a * embed γ (LogicNat.succ b)
    rw [LogicNat.add_succ, embed_succ, embed_succ, ih]
    ring

theorem embed_eq_pow (γ : Generator) (n : LogicNat) :
    embed γ n = γ.value ^ (LogicNat.toNat n) := by
  induction n with
  | identity => simp [embed, LogicNat.toNat]
  | step n ih =>
    show γ.value * embed γ n = γ.value ^ (Nat.succ (LogicNat.toNat n))
    rw [ih, pow_succ]
    ring

private theorem log_generator_ne_zero (γ : Generator) :
    Real.log γ.value ≠ 0 := by
  intro h

  rcases (Real.log_eq_zero.mp h) with h0 | h1 | hneg
  · exact (lt_irrefl (0 : ℝ)) (h0 ▸ γ.pos)
  · exact γ.nontrivial h1
  · linarith [γ.pos]

theorem embed_injective (γ : Generator) : Function.Injective (embed γ) := by
  intro a b hab

  rw [embed_eq_pow, embed_eq_pow] at hab

  have hpos_a : 0 < γ.value ^ (LogicNat.toNat a) := pow_pos γ.pos _
  have hpos_b : 0 < γ.value ^ (LogicNat.toNat b) := pow_pos γ.pos _
  have hlog : Real.log (γ.value ^ (LogicNat.toNat a))
              = Real.log (γ.value ^ (LogicNat.toNat b)) := by
    exact congrArg Real.log hab
  rw [Real.log_pow, Real.log_pow] at hlog

  have hne := log_generator_ne_zero γ
  have hcast : ((LogicNat.toNat a : ℝ)) = ((LogicNat.toNat b : ℝ)) := by
    have := mul_right_cancel₀ hne hlog
    exact this
  have h_nat : LogicNat.toNat a = LogicNat.toNat b := by exact_mod_cast hcast

  have := congrArg LogicNat.fromNat h_nat
  rw [LogicNat.fromNat_toNat, LogicNat.fromNat_toNat] at this
  exact this

private theorem pow_le_pow_iff_of_one_lt {γ : ℝ} (hγ : 1 < γ) (n m : Nat) :
    γ ^ n ≤ γ ^ m ↔ n ≤ m := by
  constructor
  · intro h
    by_contra hlt
    push_neg at hlt
    have : γ ^ m < γ ^ n := pow_lt_pow_right₀ hγ hlt
    linarith
  · intro h
    exact pow_le_pow_right₀ (le_of_lt hγ) h

private theorem pow_lt_pow_iff_of_one_lt {γ : ℝ} (hγ : 1 < γ) (n m : Nat) :
    γ ^ n < γ ^ m ↔ n < m := by
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have := pow_le_pow_right₀ (le_of_lt hγ) hle
    linarith
  · intro h
    exact pow_lt_pow_right₀ hγ h

theorem embed_le_iff_of_one_lt (γ : Generator) (hγ : 1 < γ.value) (a b : LogicNat) :
    embed γ a ≤ embed γ b ↔ a ≤ b := by
  rw [embed_eq_pow, embed_eq_pow, pow_le_pow_iff_of_one_lt hγ, ← LogicNat.toNat_le]

theorem embed_lt_iff_of_one_lt (γ : Generator) (hγ : 1 < γ.value) (a b : LogicNat) :
    embed γ a < embed γ b ↔ a < b := by
  rw [embed_eq_pow, embed_eq_pow, pow_lt_pow_iff_of_one_lt hγ, ← LogicNat.toNat_lt]

theorem embed_strictMono_of_one_lt (γ : Generator) (hγ : 1 < γ.value) :
    StrictMono (embed γ) :=
  fun _ _ h => (embed_lt_iff_of_one_lt γ hγ _ _).mpr h

end ArithmeticFromLogic
end Foundation
end RecognitionPhysics.Derivation
