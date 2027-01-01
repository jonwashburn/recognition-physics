import RecognitionPhysics.Derivation.Foundation.NativeSecondInsertionGram

namespace RecognitionPhysics.Derivation.Foundation.NativeRecordedChargeSource

open Matrix Kronecker NativeSecondInsertionGram

abbrev Occupation := Fin 2 × Fin 2

def clockBlock (out input : Fin 2) : M4 :=
  if input = 0 then (if out = 0 then stay else NativeSecondInsertionGram.flip)
  else (if out = 0 then -NativeSecondInsertionGram.flip else -stay)

def stepBlock (y x : Occupation) : M16 :=
  if x = (1, 0) then
    -((clockBlock y.1 0 ⊗ₖ clockBlock y.2 1) * (D ⊗ₖ D))
  else if x = (0, 1) then
    (clockBlock y.1 1 ⊗ₖ clockBlock y.2 0) * (D ⊗ₖ D)
  else -(clockBlock y.1 x.1 ⊗ₖ clockBlock y.2 x.2)

def readyForward := product plus minus
def readyReverse := product minus plus
def dressedForward := (D ⊗ₖ D) *ᵥ readyForward
def dressedReverse := (D ⊗ₖ D) *ᵥ readyReverse

theorem first_forward : ∀ y : Occupation,
    stepBlock y (0, 0) *ᵥ readyForward =
      if y = (1, 0) then -dressedForward else 0 := by decide +kernel

theorem first_reverse : ∀ y : Occupation,
    stepBlock y (0, 0) *ᵥ readyReverse =
      if y = (0, 1) then -dressedReverse else 0 := by decide +kernel

theorem second_forward : ∀ y : Occupation,
    stepBlock y (1, 0) *ᵥ (-dressedForward) =
      if y = (1, 1) then -dressedForward else 0 := by
  intro y
  fin_cases y <;> decide +kernel

theorem second_reverse : ∀ y : Occupation,
    stepBlock y (0, 1) *ᵥ (-dressedReverse) =
      if y = (1, 1) then dressedReverse else 0 := by
  intro y
  fin_cases y <;> decide +kernel

def current (y x : Occupation) : Fin 3 → ℤ :=
  ![(y.1.val : ℤ) - x.2.val, (x.1.val : ℤ) - x.2.val,
    (y.2.val : ℤ) - x.1.val]

theorem forward_currents :
    current (1, 0) (0, 0) = ![1, 0, 0] ∧
    current (1, 1) (1, 0) = ![1, 1, 0] := by decide +kernel

theorem reverse_currents :
    current (0, 1) (0, 0) = ![0, 0, 1] ∧
    current (1, 1) (0, 1) = ![0, -1, 1] := by decide +kernel

def flux (n c d : ℤ) (x : Occupation) : Fin 3 → ℤ :=
  ![n + x.1.val - c, n, -n + x.2.val - d]

theorem field_translation (n c d : ℤ) (y x : Occupation) :
    flux n c d x + current y x = flux (n + current y x 1) c d y := by
  ext i
  fin_cases i <;> norm_num [flux, current, Pi.add_apply] <;> ring

end RecognitionPhysics.Derivation.Foundation.NativeRecordedChargeSource
