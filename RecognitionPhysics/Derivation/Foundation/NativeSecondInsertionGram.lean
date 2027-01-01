import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.NativeSecondInsertionGram

open Matrix Kronecker

abbrev M4 := Matrix (Fin 4) (Fin 4) ℚ
abbrev M16 := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ
abbrev M32 := Matrix (Fin 2 × (Fin 4 × Fin 4)) (Fin 2 × (Fin 4 × Fin 4)) ℚ

def L : M4 := fun i j => if j.val = (i.val + 1) % 4 then 1 else 0
def D : M4 := Matrix.diagonal ![1, -1, -1, 1]
def stay : M4 := (1 / 2 : ℚ) • (D * (1 - L))
def flip : M4 := (1 / 2 : ℚ) • (D * (1 + L))
def A : M4 := (1 / 4 : ℚ) • ((2 : ℚ) • (1 : M4) - L - L.transpose)
def F : M4 := 1 - A
def shiftedA : M4 := D * A * D
def shiftedF : M4 := D * F * D

theorem stay_gram : stay.transpose * stay = A := by decide +kernel
theorem flip_gram : flip.transpose * flip = F := by decide +kernel

def oneToTwo : M32 := fun i j =>
  if i.1 = j.1 then
    if i.1 = 0 then shiftedF i.2.1 j.2.1 * shiftedA i.2.2 j.2.2
    else shiftedA i.2.1 j.2.1 * shiftedF i.2.2 j.2.2
  else 0

def zeroToTwo : M16 := (F * F) ⊗ₖ (A * A) + (A * A) ⊗ₖ (F * F)

def plus : Fin 4 → ℚ := fun _ => 1 / 2
def minus : Fin 4 → ℚ := ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
def product (v w : Fin 4 → ℚ) : Fin 4 × Fin 4 → ℚ := fun i => v i.1 * w i.2

theorem oneToTwo_diagonal : ∀ i, oneToTwo i i = 1 / 4 := by decide +kernel

theorem oneToTwo_square_origin :
    (oneToTwo * oneToTwo) (0, (0, 0)) (0, (0, 0)) = 9 / 64 := by
  decide +kernel

theorem oneToTwo_not_projector : oneToTwo * oneToTwo ≠ oneToTwo := by
  intro h
  have he := congrArg (fun m : M32 => m (0, (0, 0)) (0, (0, 0))) h
  change (oneToTwo * oneToTwo) (0, (0, 0)) (0, (0, 0)) =
    oneToTwo (0, (0, 0)) (0, (0, 0)) at he
  rw [oneToTwo_square_origin, oneToTwo_diagonal] at he
  norm_num at he

theorem zeroToTwo_diagonal : ∀ i, zeroToTwo i i = 9 / 32 := by decide +kernel

theorem ready_forward : zeroToTwo *ᵥ product plus minus = product plus minus := by
  decide +kernel

theorem ready_reverse : zeroToTwo *ᵥ product minus plus = product minus plus := by
  decide +kernel

theorem dark_plus : zeroToTwo *ᵥ product plus plus = 0 := by decide +kernel
theorem dark_minus : zeroToTwo *ᵥ product minus minus = 0 := by decide +kernel

theorem ready_forward_norm :
    ∑ i : Fin 4 × Fin 4, (product plus minus i) ^ 2 = 1 := by decide +kernel

theorem ready_reverse_norm :
    ∑ i : Fin 4 × Fin 4, (product minus plus i) ^ 2 = 1 := by decide +kernel

theorem ready_orthogonal :
    ∑ i : Fin 4 × Fin 4, product plus minus i * product minus plus i = 0 := by
  decide +kernel

theorem zeroToTwo_not_identity : zeroToTwo ≠ 1 := by
  intro h
  have he := congrArg (fun m : M16 => m (0, 0) (0, 0)) h
  change zeroToTwo (0, 0) (0, 0) = (1 : M16) (0, 0) (0, 0) at he
  rw [zeroToTwo_diagonal] at he
  norm_num at he

end RecognitionPhysics.Derivation.Foundation.NativeSecondInsertionGram
