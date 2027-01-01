import Mathlib
import RecognitionPhysics.Derivation.Foundation.TurningKept.CubeOnly

/-!
# Which moments see the difference?

The final comparison evaluates a quartic expression along an axis
and along a diagonal. The values differ even on the unit sphere.
-/

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

def quadRead (a b c d e f x y z : ℝ) : ℝ := a * x ^ 2 + b * y ^ 2 + c * z ^ 2 + d * x * y + e * x * z + f * y * z

theorem cube_quadratic_round (a b c d e f : ℝ)
    (hz : ∀ x y z : ℝ, quadRead a b c d e f (-y) x z = quadRead a b c d e f x y z)
    (hx : ∀ x y z : ℝ, quadRead a b c d e f x (-z) y = quadRead a b c d e f x y z) :
    d = 0 ∧ e = 0 ∧ f = 0 ∧ a = b ∧ b = c := by
  have h1 := hz 1 0 0
  have h2 := hz 1 1 0
  have h3 := hz 1 0 1
  have h4 := hz 0 1 1
  have h5 := hx 0 1 0
  simp only [quadRead] at h1 h2 h3 h4 h5
  norm_num at h1 h2 h3 h4 h5
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem quart_quarter_z (x y z : ℝ) : quart ![-y, x, z] = quart ![x, y, z] := by
  rw [quart_eq, quart_eq]; simp; ring

theorem quart_quarter_x (x y z : ℝ) : quart ![x, -z, y] = quart ![x, y, z] := by
  rw [quart_eq, quart_eq]; simp; ring

theorem quart_not_round :
    quart ![1, 0, 0] - 3 / 5 * sq3 ![1, 0, 0] ^ 2 = 2 / 5 ∧
      quart ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] -
        3 / 5 * sq3 ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3] ^ 2 = -4 / 15 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : Real.sqrt 3 ^ 4 = 9 := by rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring, h3]; norm_num
  refine ⟨by rw [quart_eq, sq3_eq]; simp; norm_num, ?_⟩
  rw [quart_eq, sq3_eq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    div_pow, one_pow, h3, h3']
  norm_num

end RecognitionPhysics.Derivation.Foundation.TurningKept
