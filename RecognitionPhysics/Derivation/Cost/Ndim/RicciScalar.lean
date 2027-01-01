import RecognitionPhysics.Derivation.Cost.Ndim.Core

namespace RecognitionPhysics.Derivation
namespace Cost
namespace Ndim

noncomputable section

def ricciQ (a b q : ℝ) : ℝ :=
  (a + b) * ((a + b) * Real.cosh q - 2 * Real.sinh q) /
    (2 * (Real.sinh q) ^ 2 * ((a + b) * Real.cosh q - Real.sinh q) ^ 2)

def ricciZexp (a b q : ℝ) : ℝ :=
  let Z := Real.exp (2 * q)
  4 * (a + b) * Real.exp (3 * q) *
    ((a + b - 2) * Z + (a + b + 2)) /
    ((Z - 1) ^ 2 * ((a + b - 1) * Z + (a + b + 1)) ^ 2)

def ricciW (a b w : ℝ) : ℝ :=
  4 * (a + b) * w ^ 3 *
    ((a + b - 2) * w ^ 2 + (a + b + 2)) /
    ((w ^ 2 - 1) ^ 2 * ((a + b - 1) * w ^ 2 + (a + b + 1)) ^ 2)

private theorem exp_two_mul (q : ℝ) :
    Real.exp (2 * q) = (Real.exp q) ^ 2 := by
  rw [show (2 : ℝ) * q = q + q from by ring, Real.exp_add]; ring

private theorem exp_three_mul (q : ℝ) :
    Real.exp (3 * q) = (Real.exp q) ^ 3 := by
  rw [show (3 : ℝ) * q = q + (q + q) from by ring, Real.exp_add, Real.exp_add]; ring

theorem ricciZexp_eq_ricciW (a b q : ℝ) :
    ricciZexp a b q = ricciW a b (Real.exp q) := by
  unfold ricciZexp ricciW; rw [exp_two_mul, exp_three_mul]

theorem ricciQ_eq_ricciW (a b q : ℝ)
    (hq : q ≠ 0)
    (hLC : (a + b) * Real.cosh q - Real.sinh q ≠ 0) :
    ricciQ a b q = ricciW a b (Real.exp q) := by
  set w := Real.exp q with hw_def
  have hw_pos : 0 < w := Real.exp_pos q
  have hw_ne : w ≠ 0 := hw_pos.ne'
  have hsinh_ne : Real.sinh q ≠ 0 := Real.sinh_ne_zero.mpr hq
  have hcosh_w : Real.cosh q = (w ^ 2 + 1) / (2 * w) := by
    rw [Real.cosh_eq, Real.exp_neg]; field_simp; ring
  have hsinh_w : Real.sinh q = (w ^ 2 - 1) / (2 * w) := by
    rw [Real.sinh_eq, Real.exp_neg]; field_simp; ring
  have hw2m1 : w ^ 2 - 1 ≠ 0 := by
    intro h; exact hsinh_ne (by rw [hsinh_w, h, zero_div])
  have hLCw : (a + b - 1) * w ^ 2 + (a + b + 1) ≠ 0 := by
    intro h; apply hLC; rw [hcosh_w, hsinh_w]; field_simp; linarith
  show ricciQ a b q = ricciW a b w
  unfold ricciQ ricciW
  rw [hcosh_w, hsinh_w]
  field_simp [hw_ne, hw2m1, hLCw]
  ring

theorem ricci_scalar_equiv (a b q : ℝ)
    (hq : q ≠ 0)
    (hLC : (a + b) * Real.cosh q - Real.sinh q ≠ 0) :
    ricciQ a b q = ricciZexp a b q := by
  rw [ricciQ_eq_ricciW a b q hq hLC, ricciZexp_eq_ricciW]

end

end Ndim
end Cost
end RecognitionPhysics.Derivation
