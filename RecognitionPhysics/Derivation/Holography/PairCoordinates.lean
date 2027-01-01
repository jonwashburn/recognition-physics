import RecognitionPhysics.Derivation.Holography.ChainSeams
import RecognitionPhysics.Holography.CellGluedPair

namespace RecognitionPhysics.Derivation.Holography.PairCoordinates

open RecognitionPhysics.Holography.CellGluedPair
open CellCoordinates ChainRecords ChainSeams

def bitsToNat : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, f => Nat.bit (f 0) (bitsToNat (fun i : Fin n => f i.succ))

theorem below {n : ℕ} (f : Fin n → Bool) : bitsToNat f < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ n ih =>
    have h := ih (fun i => f i.succ)
    rw [bitsToNat, Nat.bit_val, pow_succ]
    cases f 0 <;> simp <;> omega

theorem bitsToNat_bit {n : ℕ} (f : Fin n → Bool) (i : Fin n) :
    (bitsToNat f).testBit i.val = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      rw [bitsToNat]
      exact Nat.testBit_bit_zero _ _
    | succ i =>
      rw [bitsToNat, Fin.val_succ, Nat.testBit_bit_succ]
      exact ih (fun j => f j.succ) i

def binary (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) where
  toFun c i := Nat.testBit c.val i.val
  invFun f := ⟨bitsToNat f, below f⟩
  left_inv c := by
    apply Fin.ext
    let f : Fin n → Bool := fun i => c.val.testBit i.val
    change bitsToNat f = c.val
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact bitsToNat_bit f ⟨i, hi⟩
    · have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
      rw [Nat.testBit_eq_false_of_lt ((below f).trans_le hle),
          Nat.testBit_eq_false_of_lt (c.isLt.trans_le hle)]
  right_inv f := funext (bitsToNat_bit f)

def grouping : (Fin 12 → Bool) ≃ Chain 2 where
  toFun u := ![(u 0, u 1, u 2, u 3), (u 4, u 5, u 6, u 7), (u 8, u 9, u 10, u 11)]
  invFun c := ![(c 0).1, (c 0).2.1, (c 0).2.2.1, (c 0).2.2.2,
                (c 1).1, (c 1).2.1, (c 1).2.2.1, (c 1).2.2.2,
                (c 2).1, (c 2).2.1, (c 2).2.2.1, (c 2).2.2.2]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv c := by funext i; fin_cases i <;> rfl

def layers : CellPairCfg ≃ Chain 2 := (binary 12).trans grouping

def asList (b : Boundary 2) : List Bool :=
  [b.1, b.2.1, (b.2.2 0).1, (b.2.2 0).2.1, (b.2.2 0).2.2.1, (b.2.2 0).2.2.2,
   (b.2.2 1).1, (b.2.2 1).2.1, (b.2.2 1).2.2.1, (b.2.2 1).2.2.2]

def ten (a b u v w z r s t q : Bool) : Boundary 2 :=
  (a, b, ![(u, v, w, z), (r, s, t, q)])

def unlist : List Bool → Boundary 2
  | [a, b, u, v, w, z, r, s, t, q] => ten a b u v w z r s t q
  | _ => (false, false, fun _ => (false, false, false, false))

theorem unlist_asList (b : Boundary 2) : unlist (asList b) = b := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext i
  fin_cases i <;> rfl

theorem asList_injective : Function.Injective asList :=
  Function.LeftInverse.injective unlist_asList

theorem asList_external (c : CellPairCfg) :
    asList (external (layers c)) = faceRecord c := by
  simp only [asList, external, sides, mark, closed, column, row, otherColumn,
    otherRow, faceRecord, closedOn, Bool.xor_assoc]
  rfl

theorem seam_exact (c : CellPairCfg) : seams (n := 1) (layers c) 0 = seamClosed c := rfl

end RecognitionPhysics.Derivation.Holography.PairCoordinates
