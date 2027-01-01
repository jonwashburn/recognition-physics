import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.Orbit
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.OrbitArithmetic

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus

namespace DistinctionNat

def truncatedSub : DistinctionNat → DistinctionNat → DistinctionNat
  | a, zero => a
  | zero, succ _ => zero
  | succ a, succ b => truncatedSub a b

def leq : DistinctionNat → DistinctionNat → Bool
  | zero, _ => true
  | succ _, zero => false
  | succ a, succ b => leq a b

def absDiff (a b : DistinctionNat) : DistinctionNat :=
  truncatedSub a b + truncatedSub b a

theorem toNat_truncatedSub (a b : DistinctionNat) :
    (truncatedSub a b).toNat = a.toNat - b.toNat := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ b => simp [truncatedSub]
  | succ a ih =>
      cases b with
      | zero => rfl
      | succ b =>
          simp [truncatedSub, ih]

theorem leq_eq_true_iff (a b : DistinctionNat) :
    leq a b = true ↔ a.toNat ≤ b.toNat := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => exact ⟨fun _ => Nat.le_refl 0, fun _ => rfl⟩
      | succ b => exact ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | succ a ih =>
      cases b with
      | zero =>
          show (false = true) ↔ (toNat a).succ ≤ (0 : Nat)
          exact ⟨fun h => Bool.noConfusion h,
                 fun h => absurd h (Nat.not_succ_le_zero _)⟩
      | succ b =>
          show leq a b = true ↔ (toNat a).succ ≤ (toNat b).succ
          rw [ih, Nat.succ_le_succ_iff]

theorem leq_eq_false_iff (a b : DistinctionNat) :
    leq a b = false ↔ b.toNat < a.toNat := by
  rw [← Bool.not_eq_true, leq_eq_true_iff]
  omega

theorem toNat_absDiff (a b : DistinctionNat) :
    (absDiff a b).toNat =
      Int.natAbs ((a.toNat : ℤ) - (b.toNat : ℤ)) := by
  unfold absDiff
  rw [toNat_add, toNat_truncatedSub, toNat_truncatedSub]
  by_cases h : b.toNat ≤ a.toNat
  · have hzero : b.toNat - a.toNat = 0 := Nat.sub_eq_zero_of_le h
    rw [hzero, Nat.add_zero]
    have hnonneg : 0 ≤ (a.toNat : ℤ) - (b.toNat : ℤ) := by
      omega
    have hcast : ((Int.natAbs ((a.toNat : ℤ) - (b.toNat : ℤ)) : ℤ) =
        (a.toNat : ℤ) - (b.toNat : ℤ)) := by
      rw [Int.natAbs_of_nonneg hnonneg]
    apply Nat.cast_injective (R := ℤ)
    rw [hcast]
    omega
  · have hle : a.toNat ≤ b.toNat := by omega
    have hzero : a.toNat - b.toNat = 0 := Nat.sub_eq_zero_of_le hle
    rw [hzero, Nat.zero_add]
    have hnonpos : (a.toNat : ℤ) - (b.toNat : ℤ) ≤ 0 := by
      omega
    have hcast : ((Int.natAbs ((a.toNat : ℤ) - (b.toNat : ℤ)) : ℤ) =
        -((a.toNat : ℤ) - (b.toNat : ℤ))) := by
      have hneg_nonneg : 0 ≤ -((a.toNat : ℤ) - (b.toNat : ℤ)) := by
        omega
      have hneg_abs : ((Int.natAbs (-((a.toNat : ℤ) - (b.toNat : ℤ))) : ℤ) =
          -((a.toNat : ℤ) - (b.toNat : ℤ))) := by
        rw [Int.natAbs_of_nonneg hneg_nonneg]
      rwa [Int.natAbs_neg] at hneg_abs
    apply Nat.cast_injective (R := ℤ)
    rw [hcast]
    omega

end DistinctionNat

structure SignedOrbit where
  pos : DistinctionNat
  neg : DistinctionNat
  deriving DecidableEq, Repr

namespace SignedOrbit

def toInt (z : SignedOrbit) : ℤ :=
  (z.pos.toNat : ℤ) - (z.neg.toNat : ℤ)

@[simp] theorem toInt_mk (a b : DistinctionNat) :
    toInt ⟨a, b⟩ = (a.toNat : ℤ) - (b.toNat : ℤ) := by
  rfl

def zero : SignedOrbit :=
  ⟨DistinctionNat.zero, DistinctionNat.zero⟩

@[simp] theorem zero_toInt :
    zero.toInt = 0 := by
  rfl

def one : SignedOrbit :=
  ⟨DistinctionNat.succ DistinctionNat.zero, DistinctionNat.zero⟩

@[simp] theorem one_toInt :
    one.toInt = 1 := by
  rfl

def ofOrbit (n : DistinctionNat) : SignedOrbit :=
  ⟨n, DistinctionNat.zero⟩

@[simp] theorem ofOrbit_toInt (n : DistinctionNat) :
    (ofOrbit n).toInt = n.toNat := by
  show (n.toNat : ℤ) - 0 = n.toNat
  ring

def add (a b : SignedOrbit) : SignedOrbit where
  pos := a.pos + b.pos
  neg := a.neg + b.neg

@[simp] theorem add_pos (a b : SignedOrbit) :
    (add a b).pos = a.pos + b.pos := rfl

@[simp] theorem add_neg (a b : SignedOrbit) :
    (add a b).neg = a.neg + b.neg := rfl

theorem add_toInt (a b : SignedOrbit) :
    (add a b).toInt = a.toInt + b.toInt := by
  show ((a.pos + b.pos).toNat : ℤ) - ((a.neg + b.neg).toNat : ℤ) =
    ((a.pos.toNat : ℤ) - (a.neg.toNat : ℤ)) +
    ((b.pos.toNat : ℤ) - (b.neg.toNat : ℤ))
  rw [DistinctionNat.toNat_add, DistinctionNat.toNat_add]
  push_cast
  ring

def negate (a : SignedOrbit) : SignedOrbit where
  pos := a.neg
  neg := a.pos

@[simp] theorem negate_pos (a : SignedOrbit) :
    (negate a).pos = a.neg := rfl

@[simp] theorem negate_neg (a : SignedOrbit) :
    (negate a).neg = a.pos := rfl

theorem negate_toInt (a : SignedOrbit) :
    (negate a).toInt = -a.toInt := by
  show (a.neg.toNat : ℤ) - (a.pos.toNat : ℤ) =
    -((a.pos.toNat : ℤ) - (a.neg.toNat : ℤ))
  ring

def mul (a b : SignedOrbit) : SignedOrbit where
  pos := a.pos * b.pos + a.neg * b.neg
  neg := a.pos * b.neg + a.neg * b.pos

@[simp] theorem mul_pos (a b : SignedOrbit) :
    (mul a b).pos = a.pos * b.pos + a.neg * b.neg := rfl

@[simp] theorem mul_neg (a b : SignedOrbit) :
    (mul a b).neg = a.pos * b.neg + a.neg * b.pos := rfl

theorem mul_toInt (a b : SignedOrbit) :
    (mul a b).toInt = a.toInt * b.toInt := by
  show ((a.pos * b.pos + a.neg * b.neg).toNat : ℤ) -
      ((a.pos * b.neg + a.neg * b.pos).toNat : ℤ) =
    ((a.pos.toNat : ℤ) - (a.neg.toNat : ℤ)) *
    ((b.pos.toNat : ℤ) - (b.neg.toNat : ℤ))
  rw [DistinctionNat.toNat_add, DistinctionNat.toNat_add,
      DistinctionNat.toNat_mul, DistinctionNat.toNat_mul,
      DistinctionNat.toNat_mul, DistinctionNat.toNat_mul]
  push_cast
  ring

def sub (a b : SignedOrbit) : SignedOrbit :=
  add a (negate b)

theorem sub_toInt (a b : SignedOrbit) :
    (sub a b).toInt = a.toInt - b.toInt := by
  show (add a (negate b)).toInt = a.toInt - b.toInt
  rw [add_toInt, negate_toInt]
  ring

def scaleByNat (z : SignedOrbit) (d : DistinctionNat) : SignedOrbit where
  pos := z.pos * d
  neg := z.neg * d

@[simp] theorem scaleByNat_pos (z : SignedOrbit) (d : DistinctionNat) :
    (z.scaleByNat d).pos = z.pos * d := rfl

@[simp] theorem scaleByNat_neg (z : SignedOrbit) (d : DistinctionNat) :
    (z.scaleByNat d).neg = z.neg * d := rfl

theorem scaleByNat_toInt (z : SignedOrbit) (d : DistinctionNat) :
    (z.scaleByNat d).toInt = z.toInt * (d.toNat : ℤ) := by
  show ((z.pos * d).toNat : ℤ) - ((z.neg * d).toNat : ℤ) =
    ((z.pos.toNat : ℤ) - (z.neg.toNat : ℤ)) * (d.toNat : ℤ)
  rw [DistinctionNat.toNat_mul, DistinctionNat.toNat_mul]
  push_cast
  ring

def balanced (a b : SignedOrbit) : Prop :=
  a.pos + b.neg = b.pos + a.neg

instance instDecidableBalanced (a b : SignedOrbit) :
    Decidable (balanced a b) := by
  unfold balanced
  infer_instance

theorem balanced_iff_toNat_eq (a b : SignedOrbit) :
    balanced a b ↔
      a.pos.toNat + b.neg.toNat = b.pos.toNat + a.neg.toNat := by
  unfold balanced
  constructor
  · intro h
    have := congrArg DistinctionNat.toNat h
    rwa [DistinctionNat.toNat_add, DistinctionNat.toNat_add] at this
  · intro h
    apply DistinctionNat.toNat_inj
    rw [DistinctionNat.toNat_add, DistinctionNat.toNat_add]
    exact h

theorem balanced_iff_toInt_eq (a b : SignedOrbit) :
    balanced a b ↔ a.toInt = b.toInt := by
  rw [balanced_iff_toNat_eq]
  unfold SignedOrbit.toInt

  constructor
  · intro h; omega
  · intro h; omega

theorem balanced_refl (a : SignedOrbit) : balanced a a := by
  unfold balanced
  rw [DistinctionNat.add_comm]

theorem balanced_symm {a b : SignedOrbit} (h : balanced a b) :
    balanced b a := by
  unfold balanced at *
  exact h.symm

theorem balanced_trans {a b c : SignedOrbit}
    (hab : balanced a b) (hbc : balanced b c) : balanced a c := by
  rw [balanced_iff_toNat_eq] at hab hbc ⊢
  omega

theorem balanced_equivalence : Equivalence balanced := {
  refl := balanced_refl
  symm := balanced_symm
  trans := balanced_trans
}

def nonneg (z : SignedOrbit) : Prop :=
  ∃ k : DistinctionNat, SignedOrbit.balanced z (SignedOrbit.ofOrbit k)

def nonnegFlag (z : SignedOrbit) : Bool :=
  DistinctionNat.leq z.neg z.pos

def negativeFlag (z : SignedOrbit) : Bool :=
  !z.nonnegFlag

def le (a b : SignedOrbit) : Prop :=
  nonneg (SignedOrbit.sub b a)

def lt (a b : SignedOrbit) : Prop :=
  le a b ∧ ¬ SignedOrbit.balanced a b

def abs (z : SignedOrbit) : DistinctionNat :=
  DistinctionNat.absDiff z.pos z.neg

theorem nonnegFlag_eq_true_iff (z : SignedOrbit) :
    z.nonnegFlag = true ↔ 0 ≤ z.toInt := by
  unfold nonnegFlag SignedOrbit.toInt
  rw [DistinctionNat.leq_eq_true_iff]
  constructor
  · intro h; omega
  · intro h; omega

theorem nonnegFlag_eq_false_iff (z : SignedOrbit) :
    z.nonnegFlag = false ↔ z.toInt < 0 := by
  rw [← Bool.not_eq_true, nonnegFlag_eq_true_iff]
  constructor
  · intro h; omega
  · intro h; omega

theorem nonneg_iff_toInt_nonneg (z : SignedOrbit) :
    nonneg z ↔ 0 ≤ z.toInt := by
  constructor
  · intro h
    rcases h with ⟨k, hk⟩
    have hdisplay := (SignedOrbit.balanced_iff_toInt_eq z (SignedOrbit.ofOrbit k)).mp hk
    rw [SignedOrbit.ofOrbit_toInt] at hdisplay
    omega
  · intro hz
    refine ⟨DistinctionNat.ofNat z.toInt.toNat, ?_⟩
    rw [SignedOrbit.balanced_iff_toInt_eq, SignedOrbit.ofOrbit_toInt,
      DistinctionNat.toNat_ofNat]
    omega

theorem nonnegFlag_eq_true_iff_nonneg (z : SignedOrbit) :
    z.nonnegFlag = true ↔ nonneg z := by
  rw [nonnegFlag_eq_true_iff, nonneg_iff_toInt_nonneg]

theorem negativeFlag_eq_true_iff_toInt_neg (z : SignedOrbit) :
    z.negativeFlag = true ↔ z.toInt < 0 := by
  unfold negativeFlag
  by_cases h : z.nonnegFlag = true
  · rw [h]
    simp
    rw [nonnegFlag_eq_true_iff] at h
    omega
  · have hf : z.nonnegFlag = false := by
      cases hflag : z.nonnegFlag with
      | false => rfl
      | true =>
          exfalso
          exact h hflag
    rw [hf]
    simp
    exact (nonnegFlag_eq_false_iff z).mp hf

theorem abs_toNat (z : SignedOrbit) :
    z.abs.toNat = Int.natAbs z.toInt := by
  unfold abs SignedOrbit.toInt
  exact DistinctionNat.toNat_absDiff z.pos z.neg

theorem abs_eq_zero_iff_toInt_eq_zero (z : SignedOrbit) :
    z.abs = DistinctionNat.zero ↔ z.toInt = 0 := by
  constructor
  · intro h
    have hnat : z.abs.toNat = 0 := by
      rw [h, DistinctionNat.toNat_zero]
    rw [abs_toNat] at hnat
    exact Int.natAbs_eq_zero.mp hnat
  · intro h
    apply DistinctionNat.toNat_inj
    rw [abs_toNat, h, Int.natAbs_zero, DistinctionNat.toNat_zero]

theorem abs_ne_zero_of_toInt_ne_zero {z : SignedOrbit}
    (h : z.toInt ≠ 0) :
    z.abs ≠ DistinctionNat.zero := by
  intro hz
  exact h ((abs_eq_zero_iff_toInt_eq_zero z).mp hz)

theorem abs_ne_zero_of_not_balanced_zero {z : SignedOrbit}
    (h : ¬ SignedOrbit.balanced z SignedOrbit.zero) :
    z.abs ≠ DistinctionNat.zero := by
  apply abs_ne_zero_of_toInt_ne_zero
  intro hz
  exact h ((SignedOrbit.balanced_iff_toInt_eq z SignedOrbit.zero).mpr (by
    rw [hz, SignedOrbit.zero_toInt]))

theorem le_iff_toInt_le (a b : SignedOrbit) :
    le a b ↔ a.toInt ≤ b.toInt := by
  unfold le
  rw [nonneg_iff_toInt_nonneg, SignedOrbit.sub_toInt]
  constructor <;> intro h <;> omega

theorem lt_iff_toInt_lt (a b : SignedOrbit) :
    lt a b ↔ a.toInt < b.toInt := by
  unfold lt
  rw [le_iff_toInt_le, SignedOrbit.balanced_iff_toInt_eq]
  exact ⟨fun h => by omega, fun h => ⟨by omega, by omega⟩⟩

end SignedOrbit

def signedOrbitEquiv (a b : SignedOrbit) : Prop :=
  SignedOrbit.balanced a b

theorem signedOrbitEquiv_equivalence :
    Equivalence signedOrbitEquiv :=
  SignedOrbit.balanced_equivalence

theorem signedOrbitEquiv_iff_toInt_eq (a b : SignedOrbit) :
    signedOrbitEquiv a b ↔ a.toInt = b.toInt :=
  SignedOrbit.balanced_iff_toInt_eq a b

def signedOrbitSetoid : Setoid SignedOrbit where
  r := signedOrbitEquiv
  iseqv := signedOrbitEquiv_equivalence

def PRCInt : Type :=
  Quot signedOrbitSetoid

namespace PRCInt

def mk (z : SignedOrbit) : PRCInt :=
  Quot.mk signedOrbitSetoid z

def toInt : PRCInt → ℤ :=
  Quot.lift SignedOrbit.toInt (by
    intro a b h
    exact (signedOrbitEquiv_iff_toInt_eq a b).mp h)

@[simp] theorem toInt_mk (z : SignedOrbit) :
    toInt (mk z) = z.toInt := by
  rfl

def zero : PRCInt :=
  mk SignedOrbit.zero

@[simp] theorem zero_toInt :
    zero.toInt = 0 := by
  rfl

def one : PRCInt :=
  mk SignedOrbit.one

@[simp] theorem one_toInt :
    one.toInt = 1 := by
  rfl

theorem mk_eq_mk_of_balanced {a b : SignedOrbit}
    (h : SignedOrbit.balanced a b) :
    mk a = mk b :=
  Quot.sound h

private theorem add_respects_balanced {a₁ a₂ b₁ b₂ : SignedOrbit}
    (ha : SignedOrbit.balanced a₁ a₂) (hb : SignedOrbit.balanced b₁ b₂) :
    SignedOrbit.balanced (SignedOrbit.add a₁ b₁) (SignedOrbit.add a₂ b₂) := by
  rw [SignedOrbit.balanced_iff_toInt_eq] at *
  rw [SignedOrbit.add_toInt, SignedOrbit.add_toInt, ha, hb]

def add : PRCInt → PRCInt → PRCInt :=
  Quot.lift₂
    (fun a b => mk (SignedOrbit.add a b))
    (by
      intro a b₁ b₂ h
      apply Quot.sound
      exact add_respects_balanced (SignedOrbit.balanced_refl a) h)
    (by
      intro a₁ a₂ b h
      apply Quot.sound
      exact add_respects_balanced h (SignedOrbit.balanced_refl b))

@[simp] theorem add_mk (a b : SignedOrbit) :
    add (mk a) (mk b) = mk (SignedOrbit.add a b) := by
  rfl

@[simp] theorem toInt_add (a b : PRCInt) :
    (add a b).toInt = a.toInt + b.toInt := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  show (SignedOrbit.add a b).toInt = a.toInt + b.toInt
  exact SignedOrbit.add_toInt a b

private theorem negate_respects_balanced {a₁ a₂ : SignedOrbit}
    (h : SignedOrbit.balanced a₁ a₂) :
    SignedOrbit.balanced (SignedOrbit.negate a₁) (SignedOrbit.negate a₂) := by
  rw [SignedOrbit.balanced_iff_toInt_eq] at *
  rw [SignedOrbit.negate_toInt, SignedOrbit.negate_toInt, h]

def negate : PRCInt → PRCInt :=
  Quot.lift
    (fun a => mk (SignedOrbit.negate a))
    (by
      intro a b h
      apply Quot.sound
      exact negate_respects_balanced h)

@[simp] theorem negate_mk (a : SignedOrbit) :
    negate (mk a) = mk (SignedOrbit.negate a) := by
  rfl

@[simp] theorem toInt_negate (a : PRCInt) :
    (negate a).toInt = -a.toInt := by
  refine Quot.induction_on a (fun a => ?_)
  show (SignedOrbit.negate a).toInt = -a.toInt
  exact SignedOrbit.negate_toInt a

theorem toInt_injective : Function.Injective toInt := by
  intro a b h
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b =>
      apply Quot.sound
      exact (signedOrbitEquiv_iff_toInt_eq a b).mpr h

private theorem mul_respects_balanced {a₁ a₂ b₁ b₂ : SignedOrbit}
    (ha : SignedOrbit.balanced a₁ a₂) (hb : SignedOrbit.balanced b₁ b₂) :
    SignedOrbit.balanced (SignedOrbit.mul a₁ b₁) (SignedOrbit.mul a₂ b₂) := by
  rw [SignedOrbit.balanced_iff_toInt_eq] at *
  rw [SignedOrbit.mul_toInt, SignedOrbit.mul_toInt, ha, hb]

def mul : PRCInt → PRCInt → PRCInt :=
  Quot.lift₂
    (fun a b => mk (SignedOrbit.mul a b))
    (by
      intro a b₁ b₂ h
      apply Quot.sound
      exact mul_respects_balanced (SignedOrbit.balanced_refl a) h)
    (by
      intro a₁ a₂ b h
      apply Quot.sound
      exact mul_respects_balanced h (SignedOrbit.balanced_refl b))

@[simp] theorem mul_mk (a b : SignedOrbit) :
    mul (mk a) (mk b) = mk (SignedOrbit.mul a b) := by
  rfl

@[simp] theorem toInt_mul (a b : PRCInt) :
    (mul a b).toInt = a.toInt * b.toInt := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  show (SignedOrbit.mul a b).toInt = a.toInt * b.toInt
  exact SignedOrbit.mul_toInt a b

def sub (a b : PRCInt) : PRCInt :=
  add a (negate b)

@[simp] theorem toInt_sub (a b : PRCInt) :
    (sub a b).toInt = a.toInt - b.toInt := by
  show (add a (negate b)).toInt = a.toInt - b.toInt
  rw [toInt_add, toInt_negate]
  ring

theorem add_comm (a b : PRCInt) : add a b = add b a := by
  apply toInt_injective
  simp [Int.add_comm]

theorem add_assoc (a b c : PRCInt) :
    add (add a b) c = add a (add b c) := by
  apply toInt_injective
  simp [Int.add_assoc]

theorem zero_add (a : PRCInt) : add zero a = a := by
  apply toInt_injective
  simp

theorem add_zero (a : PRCInt) : add a zero = a := by
  apply toInt_injective
  simp

theorem add_negate (a : PRCInt) : add a (negate a) = zero := by
  apply toInt_injective
  simp

theorem negate_add (a : PRCInt) : add (negate a) a = zero := by
  apply toInt_injective
  simp

theorem mul_comm (a b : PRCInt) : mul a b = mul b a := by
  apply toInt_injective
  simp [Int.mul_comm]

theorem mul_assoc (a b c : PRCInt) :
    mul (mul a b) c = mul a (mul b c) := by
  apply toInt_injective
  simp [Int.mul_assoc]

theorem one_mul (a : PRCInt) : mul one a = a := by
  apply toInt_injective
  simp

theorem mul_one (a : PRCInt) : mul a one = a := by
  apply toInt_injective
  simp

theorem zero_mul (a : PRCInt) : mul zero a = zero := by
  apply toInt_injective
  simp

theorem mul_zero (a : PRCInt) : mul a zero = zero := by
  apply toInt_injective
  simp

theorem left_distrib (a b c : PRCInt) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  apply toInt_injective
  simp [Int.mul_add]

theorem right_distrib (a b c : PRCInt) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  apply toInt_injective
  simp [Int.add_mul]

def ofInt (n : ℤ) : PRCInt :=
  mk ⟨DistinctionNat.ofNat n.toNat, DistinctionNat.ofNat (-n).toNat⟩

@[simp] theorem toInt_ofInt (n : ℤ) :
    (ofInt n).toInt = n := by
  show ((DistinctionNat.ofNat n.toNat).toNat : ℤ) -
      ((DistinctionNat.ofNat (-n).toNat).toNat : ℤ) = n
  rw [DistinctionNat.toNat_ofNat, DistinctionNat.toNat_ofNat]
  omega

@[simp] theorem ofInt_toInt (a : PRCInt) :
    ofInt a.toInt = a := by
  apply toInt_injective
  rw [toInt_ofInt]

def equivInt : PRCInt ≃ ℤ where
  toFun := toInt
  invFun := ofInt
  left_inv := ofInt_toInt
  right_inv := toInt_ofInt

@[simp] theorem ofInt_add (m n : ℤ) :
    ofInt (m + n) = add (ofInt m) (ofInt n) := by
  apply toInt_injective
  simp

@[simp] theorem ofInt_mul (m n : ℤ) :
    ofInt (m * n) = mul (ofInt m) (ofInt n) := by
  apply toInt_injective
  simp

@[simp] theorem ofInt_neg (n : ℤ) :
    ofInt (-n) = negate (ofInt n) := by
  apply toInt_injective
  simp

@[simp] theorem ofInt_zero : ofInt 0 = zero := by
  apply toInt_injective
  simp

@[simp] theorem ofInt_one : ofInt 1 = one := by
  apply toInt_injective
  simp

end PRCInt

namespace PRCInt

instance instZero : Zero PRCInt := ⟨zero⟩
instance instOne : One PRCInt := ⟨one⟩
instance instAdd : Add PRCInt := ⟨add⟩
instance instMul : Mul PRCInt := ⟨mul⟩
instance instNeg : Neg PRCInt := ⟨negate⟩
instance instSub : Sub PRCInt := ⟨sub⟩

@[simp] theorem add_eq (a b : PRCInt) : a + b = add a b := rfl
@[simp] theorem mul_eq (a b : PRCInt) : a * b = mul a b := rfl
@[simp] theorem neg_eq (a : PRCInt) : -a = negate a := rfl
@[simp] theorem sub_eq (a b : PRCInt) : a - b = sub a b := rfl
@[simp] theorem zero_eq : (0 : PRCInt) = zero := rfl
@[simp] theorem one_eq : (1 : PRCInt) = one := rfl

theorem toInt_add' (a b : PRCInt) :
    (a + b).toInt = a.toInt + b.toInt := by
  simp

theorem toInt_mul' (a b : PRCInt) :
    (a * b).toInt = a.toInt * b.toInt := by
  simp

theorem toInt_neg' (a : PRCInt) :
    (-a).toInt = -a.toInt := by
  simp

theorem toInt_zero' : (0 : PRCInt).toInt = 0 := by
  simp

theorem toInt_one' : (1 : PRCInt).toInt = 1 := by
  simp

end PRCInt

structure RatioOrbit where
  num : SignedOrbit
  den : DistinctionNat
  den_ne_zero : den ≠ DistinctionNat.zero

namespace RatioOrbit

theorem den_toNat_ne_zero (q : RatioOrbit) :
    q.den.toNat ≠ 0 := by
  intro h
  have hden : DistinctionNat.ofNat q.den.toNat = DistinctionNat.ofNat 0 := by
    rw [h]
  rw [DistinctionNat.ofNat_toNat, DistinctionNat.ofNat_zero] at hden
  exact q.den_ne_zero hden

def toRat (q : RatioOrbit) : ℚ :=
  (q.num.toInt : ℚ) / (q.den.toNat : ℚ)

theorem den_cast_ne_zero (q : RatioOrbit) :
    (q.den.toNat : ℚ) ≠ 0 := by
  exact_mod_cast q.den_toNat_ne_zero

def zero : RatioOrbit where
  num := SignedOrbit.zero
  den := DistinctionNat.succ DistinctionNat.zero
  den_ne_zero := by
    intro h
    exact DistinctionNat.zero_ne_succ DistinctionNat.zero h.symm

@[simp] theorem zero_toRat :
    zero.toRat = 0 := by
  unfold zero toRat
  simp

def one : RatioOrbit where
  num := SignedOrbit.one
  den := DistinctionNat.succ DistinctionNat.zero
  den_ne_zero := by
    intro h
    exact DistinctionNat.zero_ne_succ DistinctionNat.zero h.symm

@[simp] theorem one_toRat :
    one.toRat = 1 := by
  unfold one toRat
  simp

def add (a b : RatioOrbit) : RatioOrbit where
  num := SignedOrbit.add (a.num.scaleByNat b.den) (b.num.scaleByNat a.den)
  den := a.den * b.den
  den_ne_zero := DistinctionNat.mul_ne_zero a.den_ne_zero b.den_ne_zero

theorem add_toRat (a b : RatioOrbit) :
    (add a b).toRat = a.toRat + b.toRat := by
  unfold add toRat
  rw [SignedOrbit.add_toInt, SignedOrbit.scaleByNat_toInt,
      SignedOrbit.scaleByNat_toInt, DistinctionNat.toNat_mul]
  have hA : (a.den.toNat : ℚ) ≠ 0 := a.den_cast_ne_zero
  have hB : (b.den.toNat : ℚ) ≠ 0 := b.den_cast_ne_zero
  field_simp [hA, hB]
  push_cast
  ring_nf

def negate (a : RatioOrbit) : RatioOrbit where
  num := SignedOrbit.negate a.num
  den := a.den
  den_ne_zero := a.den_ne_zero

theorem negate_toRat (a : RatioOrbit) :
    (negate a).toRat = -a.toRat := by
  unfold negate toRat
  rw [SignedOrbit.negate_toInt]
  have hA : (a.den.toNat : ℚ) ≠ 0 := a.den_cast_ne_zero
  field_simp [hA]
  push_cast
  ring_nf

def sub (a b : RatioOrbit) : RatioOrbit :=
  add a (negate b)

theorem sub_toRat (a b : RatioOrbit) :
    (sub a b).toRat = a.toRat - b.toRat := by
  unfold sub
  rw [add_toRat, negate_toRat]
  ring

def mul (a b : RatioOrbit) : RatioOrbit where
  num := SignedOrbit.mul a.num b.num
  den := a.den * b.den
  den_ne_zero := DistinctionNat.mul_ne_zero a.den_ne_zero b.den_ne_zero

theorem mul_toRat (a b : RatioOrbit) :
    (mul a b).toRat = a.toRat * b.toRat := by
  unfold mul toRat
  rw [SignedOrbit.mul_toInt, DistinctionNat.toNat_mul]
  have hA : (a.den.toNat : ℚ) ≠ 0 := a.den_cast_ne_zero
  have hB : (b.den.toNat : ℚ) ≠ 0 := b.den_cast_ne_zero
  field_simp [hA, hB]
  push_cast
  ring_nf

def recipNonzero (a : RatioOrbit)
    (h : ¬ SignedOrbit.balanced a.num SignedOrbit.zero) : RatioOrbit where
  num :=
    if a.num.nonnegFlag then
      SignedOrbit.ofOrbit a.den
    else
      SignedOrbit.negate (SignedOrbit.ofOrbit a.den)
  den := a.num.abs
  den_ne_zero := SignedOrbit.abs_ne_zero_of_not_balanced_zero h

theorem recipNonzero_toRat (a : RatioOrbit)
    (h : ¬ SignedOrbit.balanced a.num SignedOrbit.zero) :
    (recipNonzero a h).toRat = (a.toRat)⁻¹ := by
  unfold recipNonzero toRat
  have hDen : (a.den.toNat : ℚ) ≠ 0 := a.den_cast_ne_zero
  have hNumInt : a.num.toInt ≠ 0 := by
    intro hz
    exact h ((SignedOrbit.balanced_iff_toInt_eq a.num SignedOrbit.zero).mpr (by
      rw [hz, SignedOrbit.zero_toInt]))
  have hNum : (a.num.toInt : ℚ) ≠ 0 := by exact_mod_cast hNumInt
  by_cases hflag : a.num.nonnegFlag = true
  · have hnonneg : 0 ≤ a.num.toInt :=
      (SignedOrbit.nonnegFlag_eq_true_iff a.num).mp hflag
    have hpos : 0 < a.num.toInt := by omega
    simp [hflag, SignedOrbit.ofOrbit_toInt, SignedOrbit.abs_toNat]
    have habs : |(a.num.toInt : ℚ)| = (a.num.toInt : ℚ) := by
      exact abs_of_pos (by exact_mod_cast hpos)
    rw [habs]
  · have hflagFalse : a.num.nonnegFlag = false := by
      cases hflag' : a.num.nonnegFlag with
      | false => rfl
      | true =>
          exfalso
          exact hflag hflag'
    have hneg : a.num.toInt < 0 :=
      (SignedOrbit.nonnegFlag_eq_false_iff a.num).mp hflagFalse
    simp [hflagFalse, SignedOrbit.ofOrbit_toInt, SignedOrbit.negate_toInt,
      SignedOrbit.abs_toNat]
    have habs : |(a.num.toInt : ℚ)| = -(a.num.toInt : ℚ) := by
      exact abs_of_neg (by exact_mod_cast hneg)
    rw [habs]
    field_simp [hDen, hNum]

def recip (a : RatioOrbit) : RatioOrbit :=
  if h : SignedOrbit.balanced a.num SignedOrbit.zero then
    zero
  else
    recipNonzero a h

theorem recip_toRat (a : RatioOrbit) :
    (recip a).toRat = (a.toRat)⁻¹ := by
  unfold recip
  by_cases h : SignedOrbit.balanced a.num SignedOrbit.zero
  · have hzero := (SignedOrbit.balanced_iff_toInt_eq a.num SignedOrbit.zero).mp h
    simp [h, hzero, toRat, zero]
  · simp [h, recipNonzero_toRat]

def crossEq (a b : RatioOrbit) : Prop :=
  SignedOrbit.balanced (a.num.scaleByNat b.den) (b.num.scaleByNat a.den)

theorem crossEq_iff_toRat_eq (a b : RatioOrbit) :
    crossEq a b ↔ a.toRat = b.toRat := by
  unfold crossEq toRat
  rw [SignedOrbit.balanced_iff_toInt_eq]
  rw [SignedOrbit.scaleByNat_toInt, SignedOrbit.scaleByNat_toInt]
  have hA : (a.den.toNat : ℚ) ≠ 0 := a.den_cast_ne_zero
  have hB : (b.den.toNat : ℚ) ≠ 0 := b.den_cast_ne_zero
  constructor
  · intro h
    field_simp
    have hQ : (a.num.toInt : ℚ) * (b.den.toNat : ℚ) =
        (b.num.toInt : ℚ) * (a.den.toNat : ℚ) := by exact_mod_cast h
    linarith
  · intro h
    have : (a.num.toInt : ℚ) * (b.den.toNat : ℚ) =
        (b.num.toInt : ℚ) * (a.den.toNat : ℚ) := by
      field_simp at h
      linarith
    have hZ : (a.num.toInt * b.den.toNat : ℤ) =
        (b.num.toInt * a.den.toNat : ℤ) := by exact_mod_cast this
    exact hZ

theorem crossEq_iff_toIntCross (a b : RatioOrbit) :
    crossEq a b ↔
      a.num.toInt * (b.den.toNat : ℤ) = b.num.toInt * (a.den.toNat : ℤ) := by
  unfold crossEq
  rw [SignedOrbit.balanced_iff_toInt_eq, SignedOrbit.scaleByNat_toInt,
      SignedOrbit.scaleByNat_toInt]

theorem crossEq_refl (a : RatioOrbit) : crossEq a a := by
  unfold crossEq
  exact SignedOrbit.balanced_refl _

theorem crossEq_symm {a b : RatioOrbit} (h : crossEq a b) : crossEq b a := by
  unfold crossEq at *
  exact SignedOrbit.balanced_symm h

theorem crossEq_trans {a b c : RatioOrbit}
    (hab : crossEq a b) (hbc : crossEq b c) : crossEq a c := by

  rw [crossEq_iff_toIntCross] at hab hbc ⊢
  have hdb : (b.den.toNat : ℤ) ≠ 0 := by have := b.den_toNat_ne_zero; omega
  apply Int.eq_of_mul_eq_mul_right hdb
  linear_combination (c.den.toNat : ℤ) * hab + (a.den.toNat : ℤ) * hbc

theorem crossEq_equivalence : Equivalence crossEq := {
  refl := crossEq_refl
  symm := crossEq_symm
  trans := crossEq_trans
}

end RatioOrbit

def ratioOrbitEquiv (a b : RatioOrbit) : Prop :=
  RatioOrbit.crossEq a b

theorem ratioOrbitEquiv_equivalence :
    Equivalence ratioOrbitEquiv :=
  RatioOrbit.crossEq_equivalence

theorem ratioOrbitEquiv_iff_toRat_eq (a b : RatioOrbit) :
    ratioOrbitEquiv a b ↔ a.toRat = b.toRat :=
  RatioOrbit.crossEq_iff_toRat_eq a b

def ratioOrbitSetoid : Setoid RatioOrbit where
  r := ratioOrbitEquiv
  iseqv := ratioOrbitEquiv_equivalence

def PRCRat : Type :=
  Quot ratioOrbitSetoid

namespace PRCRat

def mk (q : RatioOrbit) : PRCRat :=
  Quot.mk ratioOrbitSetoid q

def toRat : PRCRat → ℚ :=
  Quot.lift RatioOrbit.toRat (by
    intro a b h
    exact (ratioOrbitEquiv_iff_toRat_eq a b).mp h)

@[simp] theorem toRat_mk (q : RatioOrbit) :
    toRat (mk q) = q.toRat := by
  rfl

theorem mk_eq_mk_of_crossEq {a b : RatioOrbit}
    (h : RatioOrbit.crossEq a b) :
    mk a = mk b :=
  Quot.sound h

theorem toRat_injective : Function.Injective toRat := by
  intro a b h
  induction a using Quot.ind with
  | _ a =>
    induction b using Quot.ind with
    | _ b =>
      apply Quot.sound
      exact (ratioOrbitEquiv_iff_toRat_eq a b).mpr h

def zero : PRCRat :=
  mk RatioOrbit.zero

@[simp] theorem zero_toRat :
    zero.toRat = 0 := by
  exact RatioOrbit.zero_toRat

def one : PRCRat :=
  mk RatioOrbit.one

@[simp] theorem one_toRat :
    one.toRat = 1 := by
  exact RatioOrbit.one_toRat

private theorem add_respects_cross {a₁ a₂ b₁ b₂ : RatioOrbit}
    (ha : RatioOrbit.crossEq a₁ a₂) (hb : RatioOrbit.crossEq b₁ b₂) :
    RatioOrbit.crossEq (RatioOrbit.add a₁ b₁) (RatioOrbit.add a₂ b₂) := by
  rw [RatioOrbit.crossEq_iff_toIntCross] at ha hb ⊢
  unfold RatioOrbit.add
  simp only [SignedOrbit.add_toInt, SignedOrbit.scaleByNat_toInt, DistinctionNat.toNat_mul]
  push_cast
  linear_combination (b₁.den.toNat : ℤ) * (b₂.den.toNat : ℤ) * ha
    + (a₁.den.toNat : ℤ) * (a₂.den.toNat : ℤ) * hb

def add : PRCRat → PRCRat → PRCRat :=
  Quot.lift₂
    (fun a b => mk (RatioOrbit.add a b))
    (by
      intro a b₁ b₂ h
      apply Quot.sound
      exact add_respects_cross (RatioOrbit.crossEq_refl a) h)
    (by
      intro a₁ a₂ b h
      apply Quot.sound
      exact add_respects_cross h (RatioOrbit.crossEq_refl b))

@[simp] theorem add_mk (a b : RatioOrbit) :
    add (mk a) (mk b) = mk (RatioOrbit.add a b) := by
  rfl

@[simp] theorem toRat_add (a b : PRCRat) :
    (add a b).toRat = a.toRat + b.toRat := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  show (RatioOrbit.add a b).toRat = a.toRat + b.toRat
  exact RatioOrbit.add_toRat a b

private theorem negate_respects_cross {a b : RatioOrbit}
    (h : RatioOrbit.crossEq a b) :
    RatioOrbit.crossEq (RatioOrbit.negate a) (RatioOrbit.negate b) := by
  rw [RatioOrbit.crossEq_iff_toIntCross] at h ⊢
  unfold RatioOrbit.negate
  simp only [SignedOrbit.negate_toInt]
  linear_combination -h

def negate : PRCRat → PRCRat :=
  Quot.lift
    (fun a => mk (RatioOrbit.negate a))
    (by
      intro a b h
      apply Quot.sound
      exact negate_respects_cross h)

@[simp] theorem negate_mk (a : RatioOrbit) :
    negate (mk a) = mk (RatioOrbit.negate a) := by
  rfl

@[simp] theorem toRat_negate (a : PRCRat) :
    (negate a).toRat = -a.toRat := by
  refine Quot.induction_on a (fun a => ?_)
  show (RatioOrbit.negate a).toRat = -a.toRat
  exact RatioOrbit.negate_toRat a

def sub (a b : PRCRat) : PRCRat :=
  add a (negate b)

@[simp] theorem toRat_sub (a b : PRCRat) :
    (sub a b).toRat = a.toRat - b.toRat := by
  show (add a (negate b)).toRat = a.toRat - b.toRat
  rw [toRat_add, toRat_negate]
  ring

private theorem mul_respects_cross {a₁ a₂ b₁ b₂ : RatioOrbit}
    (ha : RatioOrbit.crossEq a₁ a₂) (hb : RatioOrbit.crossEq b₁ b₂) :
    RatioOrbit.crossEq (RatioOrbit.mul a₁ b₁) (RatioOrbit.mul a₂ b₂) := by
  rw [RatioOrbit.crossEq_iff_toIntCross] at ha hb ⊢
  unfold RatioOrbit.mul
  simp only [SignedOrbit.mul_toInt, DistinctionNat.toNat_mul]
  push_cast
  linear_combination (b₁.num.toInt * (b₂.den.toNat : ℤ)) * ha
    + (a₂.num.toInt * (a₁.den.toNat : ℤ)) * hb

def mul : PRCRat → PRCRat → PRCRat :=
  Quot.lift₂
    (fun a b => mk (RatioOrbit.mul a b))
    (by
      intro a b₁ b₂ h
      apply Quot.sound
      exact mul_respects_cross (RatioOrbit.crossEq_refl a) h)
    (by
      intro a₁ a₂ b h
      apply Quot.sound
      exact mul_respects_cross h (RatioOrbit.crossEq_refl b))

@[simp] theorem mul_mk (a b : RatioOrbit) :
    mul (mk a) (mk b) = mk (RatioOrbit.mul a b) := by
  rfl

@[simp] theorem toRat_mul (a b : PRCRat) :
    (mul a b).toRat = a.toRat * b.toRat := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  show (RatioOrbit.mul a b).toRat = a.toRat * b.toRat
  exact RatioOrbit.mul_toRat a b

private theorem recip_respects_cross {a b : RatioOrbit}
    (h : RatioOrbit.crossEq a b) :
    RatioOrbit.crossEq (RatioOrbit.recip a) (RatioOrbit.recip b) := by

  rw [RatioOrbit.crossEq_iff_toIntCross] at h
  have hda : 0 < (a.den.toNat : ℤ) := by
    have := a.den_toNat_ne_zero
    omega
  have hdb : 0 < (b.den.toNat : ℤ) := by
    have := b.den_toNat_ne_zero
    omega
  by_cases hza : SignedOrbit.balanced a.num SignedOrbit.zero
  ·
    have hza' : a.num.toInt = 0 := by
      have h0 := (SignedOrbit.balanced_iff_toInt_eq a.num SignedOrbit.zero).mp hza
      rwa [SignedOrbit.zero_toInt] at h0
    have hzb' : b.num.toInt = 0 := by
      have h0 : b.num.toInt * (a.den.toNat : ℤ) = 0 := by
        rw [← h, hza', Int.zero_mul]
      have hda' : (a.den.toNat : ℤ) ≠ 0 := by omega
      have h1 : b.num.toInt * (a.den.toNat : ℤ) = 0 * (a.den.toNat : ℤ) := by
        rw [h0, Int.zero_mul]
      exact Int.eq_of_mul_eq_mul_right hda' h1
    have hzb : SignedOrbit.balanced b.num SignedOrbit.zero := by
      rw [SignedOrbit.balanced_iff_toInt_eq, SignedOrbit.zero_toInt]
      exact hzb'
    unfold RatioOrbit.recip
    rw [dif_pos hza, dif_pos hzb]
    exact RatioOrbit.crossEq_refl RatioOrbit.zero
  ·
    have hna : a.num.toInt ≠ 0 := by
      intro hz
      apply hza
      rw [SignedOrbit.balanced_iff_toInt_eq, SignedOrbit.zero_toInt]
      exact hz
    have hnb : b.num.toInt ≠ 0 := by
      intro hz
      apply hna
      have h0 : a.num.toInt * (b.den.toNat : ℤ) = 0 := by
        rw [h, hz, Int.zero_mul]
      have hdb' : (b.den.toNat : ℤ) ≠ 0 := by omega
      have h1 : a.num.toInt * (b.den.toNat : ℤ) = 0 * (b.den.toNat : ℤ) := by
        rw [h0, Int.zero_mul]
      exact Int.eq_of_mul_eq_mul_right hdb' h1
    have hzb : ¬ SignedOrbit.balanced b.num SignedOrbit.zero := by
      intro hb
      apply hnb
      have h0 := (SignedOrbit.balanced_iff_toInt_eq b.num SignedOrbit.zero).mp hb
      rwa [SignedOrbit.zero_toInt] at h0
    unfold RatioOrbit.recip
    rw [dif_neg hza, dif_neg hzb]
    rw [RatioOrbit.crossEq_iff_toIntCross]
    simp only [RatioOrbit.recipNonzero]
    by_cases hfa : a.num.nonnegFlag = true
    · have hpa : 0 < a.num.toInt := by
        have := (SignedOrbit.nonnegFlag_eq_true_iff a.num).mp hfa
        omega
      by_cases hfb : b.num.nonnegFlag = true
      ·
        have hpb : 0 < b.num.toInt := by
          have := (SignedOrbit.nonnegFlag_eq_true_iff b.num).mp hfb
          omega
        rw [if_pos hfa, if_pos hfb, SignedOrbit.ofOrbit_toInt,
            SignedOrbit.ofOrbit_toInt, SignedOrbit.abs_toNat,
            SignedOrbit.abs_toNat]
        have haa : ((a.num.toInt.natAbs : ℕ) : ℤ) = a.num.toInt := by omega
        have hbb : ((b.num.toInt.natAbs : ℕ) : ℤ) = b.num.toInt := by omega
        rw [haa, hbb]
        linear_combination -h
      ·
        exfalso
        have hfb' : b.num.nonnegFlag = false := by
          cases hv : b.num.nonnegFlag with
          | false => rfl
          | true => exact absurd hv hfb
        have hqb : b.num.toInt < 0 :=
          (SignedOrbit.nonnegFlag_eq_false_iff b.num).mp hfb'
        have h1 : (0 : ℤ) < a.num.toInt * (b.den.toNat : ℤ) := Int.mul_pos hpa hdb
        have h2 : (0 : ℤ) < (-b.num.toInt) * (a.den.toNat : ℤ) :=
          Int.mul_pos (by omega) hda
        have h3 : (-b.num.toInt) * (a.den.toNat : ℤ) =
            -(b.num.toInt * (a.den.toNat : ℤ)) := by ring
        rw [h] at h1
        omega
    · have hfa' : a.num.nonnegFlag = false := by
        cases hv : a.num.nonnegFlag with
        | false => rfl
        | true => exact absurd hv hfa
      have hqa : a.num.toInt < 0 :=
        (SignedOrbit.nonnegFlag_eq_false_iff a.num).mp hfa'
      by_cases hfb : b.num.nonnegFlag = true
      ·
        exfalso
        have hpb : 0 < b.num.toInt := by
          have := (SignedOrbit.nonnegFlag_eq_true_iff b.num).mp hfb
          omega
        have h1 : (0 : ℤ) < (-a.num.toInt) * (b.den.toNat : ℤ) :=
          Int.mul_pos (by omega) hdb
        have h1' : (-a.num.toInt) * (b.den.toNat : ℤ) =
            -(a.num.toInt * (b.den.toNat : ℤ)) := by ring
        have h2 : (0 : ℤ) < b.num.toInt * (a.den.toNat : ℤ) := Int.mul_pos hpb hda
        rw [h] at h1'
        omega
      ·
        have hfb' : b.num.nonnegFlag = false := by
          cases hv : b.num.nonnegFlag with
          | false => rfl
          | true => exact absurd hv hfb
        have hqb : b.num.toInt < 0 :=
          (SignedOrbit.nonnegFlag_eq_false_iff b.num).mp hfb'
        rw [if_neg hfa, if_neg hfb, SignedOrbit.negate_toInt,
            SignedOrbit.negate_toInt, SignedOrbit.ofOrbit_toInt,
            SignedOrbit.ofOrbit_toInt, SignedOrbit.abs_toNat,
            SignedOrbit.abs_toNat]
        have haa : ((a.num.toInt.natAbs : ℕ) : ℤ) = -a.num.toInt := by omega
        have hbb : ((b.num.toInt.natAbs : ℕ) : ℤ) = -b.num.toInt := by omega
        rw [haa, hbb]
        linear_combination -h

def recip : PRCRat → PRCRat :=
  Quot.lift
    (fun a => mk (RatioOrbit.recip a))
    (by
      intro a b h
      apply Quot.sound
      exact recip_respects_cross h)

@[simp] theorem recip_mk (a : RatioOrbit) :
    recip (mk a) = mk (RatioOrbit.recip a) := by
  rfl

@[simp] theorem toRat_recip (a : PRCRat) :
    (recip a).toRat = (a.toRat)⁻¹ := by
  refine Quot.induction_on a (fun a => ?_)
  show (RatioOrbit.recip a).toRat = (a.toRat)⁻¹
  exact RatioOrbit.recip_toRat a

private theorem zero_num_toInt : (RatioOrbit.zero).num.toInt = 0 :=
  SignedOrbit.zero_toInt

private theorem zero_den_toNat : (RatioOrbit.zero).den.toNat = 1 := by
  show (DistinctionNat.succ DistinctionNat.zero).toNat = 1
  rw [DistinctionNat.toNat_succ, DistinctionNat.toNat_zero]

private theorem one_num_toInt : (RatioOrbit.one).num.toInt = 1 :=
  SignedOrbit.one_toInt

private theorem one_den_toNat : (RatioOrbit.one).den.toNat = 1 := by
  show (DistinctionNat.succ DistinctionNat.zero).toNat = 1
  rw [DistinctionNat.toNat_succ, DistinctionNat.toNat_zero]

def isZero : PRCRat → Prop :=
  Quot.lift
    (fun q => SignedOrbit.balanced q.num SignedOrbit.zero)
    (by
      intro a b h
      have h' := (RatioOrbit.crossEq_iff_toIntCross a b).mp h
      have hda : (a.den.toNat : ℤ) ≠ 0 := by
        have := a.den_toNat_ne_zero
        omega
      have hdb : (b.den.toNat : ℤ) ≠ 0 := by
        have := b.den_toNat_ne_zero
        omega
      apply propext
      show SignedOrbit.balanced a.num SignedOrbit.zero
          ↔ SignedOrbit.balanced b.num SignedOrbit.zero
      rw [SignedOrbit.balanced_iff_toInt_eq, SignedOrbit.balanced_iff_toInt_eq,
          SignedOrbit.zero_toInt]
      constructor
      · intro ha0
        have h0 : b.num.toInt * (a.den.toNat : ℤ) = 0 * (a.den.toNat : ℤ) := by
          rw [← h', ha0, Int.zero_mul, Int.zero_mul]
        exact Int.eq_of_mul_eq_mul_right hda h0
      · intro hb0
        have h0 : a.num.toInt * (b.den.toNat : ℤ) = 0 * (b.den.toNat : ℤ) := by
          rw [h', hb0, Int.zero_mul, Int.zero_mul]
        exact Int.eq_of_mul_eq_mul_right hdb h0)

@[simp] theorem isZero_mk (q : RatioOrbit) :
    isZero (mk q) ↔ SignedOrbit.balanced q.num SignedOrbit.zero :=
  Iff.rfl

theorem isZero_zero : isZero zero :=
  SignedOrbit.balanced_refl SignedOrbit.zero

theorem not_isZero_one : ¬ isZero one := by
  intro h1
  have h2 := (SignedOrbit.balanced_iff_toInt_eq
    SignedOrbit.one SignedOrbit.zero).mp h1
  rw [SignedOrbit.one_toInt, SignedOrbit.zero_toInt] at h2
  omega

theorem zero_ne_one : (zero : PRCRat) ≠ one := by
  intro h
  exact not_isZero_one (h ▸ isZero_zero)

theorem add_comm (a b : PRCRat) : add a b = add b a := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  show mk (RatioOrbit.add a b) = mk (RatioOrbit.add b a)
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.add
  simp only [SignedOrbit.add_toInt, SignedOrbit.scaleByNat_toInt,
    DistinctionNat.toNat_mul]
  push_cast
  ring

theorem add_assoc (a b c : PRCRat) :
    add (add a b) c = add a (add b c) := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  refine Quot.induction_on c (fun c => ?_)
  show mk (RatioOrbit.add (RatioOrbit.add a b) c)
      = mk (RatioOrbit.add a (RatioOrbit.add b c))
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.add
  simp only [SignedOrbit.add_toInt, SignedOrbit.scaleByNat_toInt,
    DistinctionNat.toNat_mul]
  push_cast
  ring

theorem zero_add (a : PRCRat) : add zero a = a := by
  refine Quot.induction_on a (fun a => ?_)
  show mk (RatioOrbit.add RatioOrbit.zero a) = mk a
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.add
  simp only [SignedOrbit.add_toInt, SignedOrbit.scaleByNat_toInt,
    DistinctionNat.toNat_mul, zero_num_toInt, zero_den_toNat]
  push_cast
  ring

theorem add_zero (a : PRCRat) : add a zero = a := by
  refine Quot.induction_on a (fun a => ?_)
  show mk (RatioOrbit.add a RatioOrbit.zero) = mk a
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.add
  simp only [SignedOrbit.add_toInt, SignedOrbit.scaleByNat_toInt,
    DistinctionNat.toNat_mul, zero_num_toInt, zero_den_toNat]
  push_cast
  ring

theorem add_negate (a : PRCRat) : add a (negate a) = zero := by
  refine Quot.induction_on a (fun a => ?_)
  show mk (RatioOrbit.add a (RatioOrbit.negate a)) = mk RatioOrbit.zero
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.add RatioOrbit.negate
  simp only [SignedOrbit.add_toInt, SignedOrbit.negate_toInt,
    SignedOrbit.scaleByNat_toInt, DistinctionNat.toNat_mul,
    zero_num_toInt, zero_den_toNat]
  push_cast
  ring

theorem negate_add (a : PRCRat) : add (negate a) a = zero := by
  refine Quot.induction_on a (fun a => ?_)
  show mk (RatioOrbit.add (RatioOrbit.negate a) a) = mk RatioOrbit.zero
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.add RatioOrbit.negate
  simp only [SignedOrbit.add_toInt, SignedOrbit.negate_toInt,
    SignedOrbit.scaleByNat_toInt, DistinctionNat.toNat_mul,
    zero_num_toInt, zero_den_toNat]
  push_cast
  ring

theorem mul_comm (a b : PRCRat) : mul a b = mul b a := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  show mk (RatioOrbit.mul a b) = mk (RatioOrbit.mul b a)
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.mul
  simp only [SignedOrbit.mul_toInt, DistinctionNat.toNat_mul]
  push_cast
  ring

theorem mul_assoc (a b c : PRCRat) :
    mul (mul a b) c = mul a (mul b c) := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  refine Quot.induction_on c (fun c => ?_)
  show mk (RatioOrbit.mul (RatioOrbit.mul a b) c)
      = mk (RatioOrbit.mul a (RatioOrbit.mul b c))
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.mul
  simp only [SignedOrbit.mul_toInt, DistinctionNat.toNat_mul]
  push_cast
  ring

theorem one_mul (a : PRCRat) : mul one a = a := by
  refine Quot.induction_on a (fun a => ?_)
  show mk (RatioOrbit.mul RatioOrbit.one a) = mk a
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.mul
  simp only [SignedOrbit.mul_toInt, DistinctionNat.toNat_mul,
    one_num_toInt, one_den_toNat]
  push_cast
  ring

theorem mul_one (a : PRCRat) : mul a one = a := by
  refine Quot.induction_on a (fun a => ?_)
  show mk (RatioOrbit.mul a RatioOrbit.one) = mk a
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.mul
  simp only [SignedOrbit.mul_toInt, DistinctionNat.toNat_mul,
    one_num_toInt, one_den_toNat]
  push_cast
  ring

theorem zero_mul (a : PRCRat) : mul zero a = zero := by
  refine Quot.induction_on a (fun a => ?_)
  show mk (RatioOrbit.mul RatioOrbit.zero a) = mk RatioOrbit.zero
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.mul
  simp only [SignedOrbit.mul_toInt, DistinctionNat.toNat_mul,
    zero_num_toInt, zero_den_toNat]
  push_cast
  ring

theorem mul_zero (a : PRCRat) : mul a zero = zero := by
  refine Quot.induction_on a (fun a => ?_)
  show mk (RatioOrbit.mul a RatioOrbit.zero) = mk RatioOrbit.zero
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.mul
  simp only [SignedOrbit.mul_toInt, DistinctionNat.toNat_mul,
    zero_num_toInt, zero_den_toNat]
  push_cast
  ring

theorem left_distrib (a b c : PRCRat) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  refine Quot.induction_on c (fun c => ?_)
  show mk (RatioOrbit.mul a (RatioOrbit.add b c))
      = mk (RatioOrbit.add (RatioOrbit.mul a b) (RatioOrbit.mul a c))
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.mul RatioOrbit.add
  simp only [SignedOrbit.add_toInt, SignedOrbit.mul_toInt,
    SignedOrbit.scaleByNat_toInt, DistinctionNat.toNat_mul]
  push_cast
  ring

theorem right_distrib (a b c : PRCRat) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  refine Quot.induction_on a (fun a => ?_)
  refine Quot.induction_on b (fun b => ?_)
  refine Quot.induction_on c (fun c => ?_)
  show mk (RatioOrbit.mul (RatioOrbit.add a b) c)
      = mk (RatioOrbit.add (RatioOrbit.mul a c) (RatioOrbit.mul b c))
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.mul RatioOrbit.add
  simp only [SignedOrbit.add_toInt, SignedOrbit.mul_toInt,
    SignedOrbit.scaleByNat_toInt, DistinctionNat.toNat_mul]
  push_cast
  ring

theorem mul_recip_cancel₀ {a : PRCRat} (h : a ≠ zero) :
    mul a (recip a) = one := by
  revert h
  refine Quot.induction_on a (fun q => ?_)
  intro h

  have hz : ¬ SignedOrbit.balanced q.num SignedOrbit.zero := by
    intro hb
    apply h
    show mk q = mk RatioOrbit.zero
    apply mk_eq_mk_of_crossEq
    rw [RatioOrbit.crossEq_iff_toIntCross]
    have h0 : q.num.toInt = 0 := by
      have h1 := (SignedOrbit.balanced_iff_toInt_eq
        q.num SignedOrbit.zero).mp hb
      rwa [SignedOrbit.zero_toInt] at h1
    rw [h0, zero_num_toInt, Int.zero_mul, Int.zero_mul]
  have hne : q.num.toInt ≠ 0 := by
    intro h0
    apply hz
    rw [SignedOrbit.balanced_iff_toInt_eq, SignedOrbit.zero_toInt]
    exact h0
  show mk (RatioOrbit.mul q (RatioOrbit.recip q)) = mk RatioOrbit.one
  apply mk_eq_mk_of_crossEq
  rw [RatioOrbit.crossEq_iff_toIntCross]
  unfold RatioOrbit.mul RatioOrbit.recip
  rw [dif_neg hz]
  simp only [RatioOrbit.recipNonzero, SignedOrbit.mul_toInt,
    DistinctionNat.toNat_mul, one_num_toInt, one_den_toNat]
  by_cases hf : q.num.nonnegFlag = true
  ·
    have hpos : 0 < q.num.toInt := by
      have := (SignedOrbit.nonnegFlag_eq_true_iff q.num).mp hf
      omega
    rw [if_pos hf, SignedOrbit.ofOrbit_toInt]
    push_cast
    have haa : ((q.num.abs.toNat : ℕ) : ℤ) = q.num.toInt := by
      rw [SignedOrbit.abs_toNat]
      omega
    rw [haa]
    ring
  ·
    have hf' : q.num.nonnegFlag = false := by
      cases hv : q.num.nonnegFlag with
      | false => rfl
      | true => exact absurd hv hf
    have hneg : q.num.toInt < 0 :=
      (SignedOrbit.nonnegFlag_eq_false_iff q.num).mp hf'
    rw [if_neg hf, SignedOrbit.negate_toInt, SignedOrbit.ofOrbit_toInt]
    push_cast
    have haa : ((q.num.abs.toNat : ℕ) : ℤ) = -q.num.toInt := by
      rw [SignedOrbit.abs_toNat]
      omega
    rw [haa]
    ring

theorem recip_mul_cancel₀ {a : PRCRat} (h : a ≠ zero) :
    mul (recip a) a = one := by
  rw [mul_comm]
  exact mul_recip_cancel₀ h

theorem recip_zero : recip zero = zero := by
  show mk (RatioOrbit.recip RatioOrbit.zero) = mk RatioOrbit.zero
  have h : SignedOrbit.balanced (RatioOrbit.zero).num SignedOrbit.zero :=
    SignedOrbit.balanced_refl SignedOrbit.zero
  unfold RatioOrbit.recip
  rw [dif_pos h]

theorem mul_recip_cancel {a : PRCRat} (h : a.toRat ≠ 0) :
    mul a (recip a) = one := by
  apply mul_recip_cancel₀
  intro hz
  apply h
  rw [hz, zero_toRat]

instance instZero : Zero PRCRat := ⟨zero⟩
instance instOne : One PRCRat := ⟨one⟩
instance instAdd : Add PRCRat := ⟨add⟩
instance instMul : Mul PRCRat := ⟨mul⟩
instance instNeg : Neg PRCRat := ⟨negate⟩
instance instSub : Sub PRCRat := ⟨sub⟩
instance instInv : Inv PRCRat := ⟨recip⟩

@[simp] theorem add_eq (a b : PRCRat) : a + b = add a b := rfl
@[simp] theorem mul_eq (a b : PRCRat) : a * b = mul a b := rfl
@[simp] theorem neg_eq (a : PRCRat) : -a = negate a := rfl
@[simp] theorem sub_eq (a b : PRCRat) : a - b = sub a b := rfl
@[simp] theorem inv_eq (a : PRCRat) : a⁻¹ = recip a := rfl
@[simp] theorem zero_eq : (0 : PRCRat) = zero := rfl
@[simp] theorem one_eq : (1 : PRCRat) = one := rfl

theorem toRat_add' (a b : PRCRat) :
    (a + b).toRat = a.toRat + b.toRat := by
  simp

theorem toRat_mul' (a b : PRCRat) :
    (a * b).toRat = a.toRat * b.toRat := by
  simp

theorem toRat_neg' (a : PRCRat) :
    (-a).toRat = -a.toRat := by
  simp

theorem toRat_inv' (a : PRCRat) :
    (a⁻¹).toRat = (a.toRat)⁻¹ := by
  simp

end PRCRat

end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
