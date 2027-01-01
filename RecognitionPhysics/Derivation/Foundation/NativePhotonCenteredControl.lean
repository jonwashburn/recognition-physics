import Mathlib.Tactic.NoncommRing

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCenteredControl

variable {A : Type*} [Ring A]

def occupationSign (n : A) : A := 2 * n - 1

theorem occupationSign_square (n : A) (hn : n * n = n) :
    occupationSign n * occupationSign n = 1 := by
  calc
    occupationSign n * occupationSign n = 4 * (n * n) - 4 * n + 1 := by
      unfold occupationSign
      simp only [show (4 : A) = 2 + 2 by norm_num, add_mul, two_mul]
      noncomm_ring
    _ = 1 := by rw [hn]; noncomm_ring

theorem occupationSign_complement (n : A) :
    occupationSign (1 - n) = -occupationSign n := by
  unfold occupationSign
  simp only [two_mul]
  noncomm_ring

theorem occupationSign_remainder (q : A) :
    1 - occupationSign q * occupationSign q = 4 * (q - q * q) := by
  unfold occupationSign
  simp only [show (4 : A) = 2 + 2 by norm_num, add_mul, two_mul]
  noncomm_ring

def branchSwitch (p s : A) : A := 1 - p + s * p

private theorem sp_square (p s : A) (hp : p * p = p)
    (hs : s * s = 1) (hsp : s * p = p * s) :
    (s * p) * (s * p) = p := by
  calc
    (s * p) * (s * p) = s * (p * s) * p := by noncomm_ring
    _ = s * (s * p) * p := by rw [← hsp]
    _ = (s * s) * (p * p) := by noncomm_ring
    _ = p := by rw [hs, hp, one_mul]

private theorem psp (p s : A) (hp : p * p = p)
    (hsp : s * p = p * s) : p * s * p = s * p := by
  calc
    p * s * p = s * p * p := by rw [← hsp]
    _ = s * (p * p) := by noncomm_ring
    _ = s * p := by rw [hp]

theorem branchSwitch_square (p s : A) (hp : p * p = p)
    (hs : s * s = 1) (hsp : s * p = p * s) :
    branchSwitch p s * branchSwitch p s = 1 := by
  calc
    branchSwitch p s * branchSwitch p s =
        1 - 2 * p + p * p + 2 * (s * p) - p * s * p - s * (p * p)
          + (s * p) * (s * p) := by
      unfold branchSwitch
      simp only [two_mul]
      noncomm_ring
    _ = 1 := by
      rw [sp_square p s hp hs hsp, psp p s hp hsp, hp]
      simp only [two_mul]
      noncomm_ring

private theorem sp_branchSwitch (p s : A) (hp : p * p = p)
    (hs : s * s = 1) (hsp : s * p = p * s) :
    (s * p) * branchSwitch p s = p := by
  calc
    (s * p) * branchSwitch p s = s * p - s * (p * p) + (s * p) * (s * p) := by
      unfold branchSwitch
      noncomm_ring
    _ = p := by rw [sp_square p s hp hs hsp, hp]; noncomm_ring

theorem branchSwitch_conjugates_axis (p s x : A) (hp : p * p = p)
    (hs : s * s = 1) (hsp : s * p = p * s)
    (hxp : x * p = p * x) (hsx : s * x = -(x * s)) :
    branchSwitch p s * x * branchSwitch p s = x * (1 - 2 * p) := by
  have hleft : branchSwitch p s * x = x * (branchSwitch p s - 2 * (s * p)) := by
    calc
      branchSwitch p s * x = x - p * x + s * (p * x) := by
        unfold branchSwitch
        noncomm_ring
      _ = x - x * p + s * (x * p) := by rw [← hxp]
      _ = x - x * p + (s * x) * p := by noncomm_ring
      _ = x - x * p + (-(x * s)) * p := by rw [hsx]
      _ = x * (branchSwitch p s - 2 * (s * p)) := by
        unfold branchSwitch
        simp only [two_mul]
        noncomm_ring
  rw [hleft]
  calc
    x * (branchSwitch p s - 2 * (s * p)) * branchSwitch p s =
        x * (branchSwitch p s * branchSwitch p s
          - 2 * ((s * p) * branchSwitch p s)) := by
      simp only [two_mul]
      noncomm_ring
    _ = x * (1 - 2 * p) := by
      rw [branchSwitch_square p s hp hs hsp, sp_branchSwitch p s hp hs hsp]

end RecognitionPhysics.Derivation.Foundation.NativePhotonCenteredControl
