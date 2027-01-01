import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

variable {A : Type*} [Ring A]

def currentOf (X B : A) : A := X * B - B * X

def shellTurning (X Y B : A) : A := X * currentOf Y B - Y * currentOf X B

theorem shell_turning_kept (X Y B : A) (hJ : currentOf X B * currentOf Y B = currentOf Y B * currentOf X B)
    (hJxB : currentOf X B * B = B * currentOf X B) (hJyB : currentOf Y B * B = B * currentOf Y B) :
    shellTurning X Y B * B = B * shellTurning X Y B := by
  have e1 : shellTurning X Y B * B - B * shellTurning X Y B =
      X * (currentOf Y B * B - B * currentOf Y B) + currentOf X B * currentOf Y B -
        (Y * (currentOf X B * B - B * currentOf X B) + currentOf Y B * currentOf X B) := by
    simp only [shellTurning, currentOf]; noncomm_ring
  have e2 : shellTurning X Y B * B - B * shellTurning X Y B = 0 := by
    rw [e1, hJxB, hJyB, hJ]; noncomm_ring
  exact sub_eq_zero.mp e2

theorem shell_turning_change (X Y B V : A) (hJ : currentOf X B * currentOf Y B = currentOf Y B * currentOf X B)
    (hJxB : currentOf X B * B = B * currentOf X B) (hJyB : currentOf Y B * B = B * currentOf Y B)
    (hXV : X * V = V * X) (hYV : Y * V = V * Y) :
    shellTurning X Y B * (B + V) - (B + V) * shellTurning X Y B =
      X * (currentOf Y B * V - V * currentOf Y B) - Y * (currentOf X B * V - V * currentOf X B) := by
  have hk := shell_turning_kept X Y B hJ hJxB hJyB
  have e : shellTurning X Y B * (B + V) - (B + V) * shellTurning X Y B =
      (shellTurning X Y B * B - B * shellTurning X Y B) + (shellTurning X Y B * V - V * shellTurning X Y B) := by
    noncomm_ring
  rw [e, hk, sub_self, zero_add]
  simp only [shellTurning]
  have h1 : X * currentOf Y B * V - V * (X * currentOf Y B) = X * (currentOf Y B * V - V * currentOf Y B) := by
    rw [show V * (X * currentOf Y B) = (V * X) * currentOf Y B by noncomm_ring, ← hXV]; noncomm_ring
  have h2 : Y * currentOf X B * V - V * (Y * currentOf X B) = Y * (currentOf X B * V - V * currentOf X B) := by
    rw [show V * (Y * currentOf X B) = (V * Y) * currentOf X B by noncomm_ring, ← hYV]; noncomm_ring
  calc (X * currentOf Y B - Y * currentOf X B) * V - V * (X * currentOf Y B - Y * currentOf X B)
      = (X * currentOf Y B * V - V * (X * currentOf Y B)) - (Y * currentOf X B * V - V * (Y * currentOf X B)) := by
        noncomm_ring
    _ = _ := by rw [h1, h2]

end RecognitionPhysics.Derivation.Foundation.TurningKept
