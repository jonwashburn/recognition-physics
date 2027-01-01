import Mathlib.Tactic.NoncommRing

namespace RecognitionPhysics.Unification.NativeSharedClockCoupling

section RingCalculation

variable {R : Type*} [Ring R]

private theorem controlled_clock_expansion (n h w v : R)
    (hwn : w * n = n * w) (hwh : w * h = h * w) (hwv : w * v = 1) :
    (1 - n + n * w) * h * (1 - n + n * v) =
      (1 - n) * h * (1 - n) + n * h * n +
        (n * h * (1 - n)) * w + ((1 - n) * h * n) * v := by
  have hwq : w * (1 - n) = (1 - n) * w := by
    rw [mul_sub, sub_mul, mul_one, one_mul, hwn]
  have h10 : (n * w) * h * (1 - n) = (n * h * (1 - n)) * w := by
    rw [mul_assoc n w h, hwh, ← mul_assoc n h w,
      mul_assoc (n * h) w (1 - n), hwq, ← mul_assoc]
  have h11 : (n * w) * h * (n * v) = n * h * n := by
    rw [mul_assoc n w h, hwh, ← mul_assoc n h w,
      mul_assoc (n * h) w (n * v), ← mul_assoc w n v, hwn,
      mul_assoc n w v, hwv, mul_one]
  calc
    _ = (1 - n) * h * (1 - n) + ((1 - n) * h * n) * v +
        (n * w) * h * (1 - n) + (n * w) * h * (n * v) := by
      noncomm_ring
    _ = _ := by rw [h10, h11]; noncomm_ring

theorem balanced_controlled_clock (n h w v : R)
    (hwn : w * n = n * w) (hwh : w * h = h * w)
    (hvn : v * n = n * v) (hvh : v * h = h * v)
    (hwv : w * v = 1) (hvw : v * w = 1) :
    (1 - n + n * w) * h * (1 - n + n * v) +
      (1 - n + n * v) * h * (1 - n + n * w) =
      2 * h - (n * h * (1 - n) + (1 - n) * h * n) * (2 - w - v) := by
  rw [controlled_clock_expansion n h w v hwn hwh hwv,
    controlled_clock_expansion n h v w hvn hvh hvw]
  noncomm_ring

theorem reflection_clock (n h : R) :
    (1 - 2 * n) * h * (1 - 2 * n) =
      h - 2 * (n * h * (1 - n) + (1 - n) * h * n) := by
  simp only [two_mul]
  noncomm_ring

theorem reflection_involution (n : R) (hn : n * n = n) :
    (1 - 2 * n) * (1 - 2 * n) = 1 := by
  simp only [two_mul]
  calc
    (1 - (n + n)) * (1 - (n + n)) =
        1 - n - n - n - n + n * n + n * n + n * n + n * n := by
      noncomm_ring
    _ = 1 := by rw [hn]; noncomm_ring

end RingCalculation

end RecognitionPhysics.Unification.NativeSharedClockCoupling
