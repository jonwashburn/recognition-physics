import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

open Matrix

noncomputable section

def columnGen (g g' w₁ w₂ w₃ b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(((g * w₃ + g' * b) / 2 : ℝ) : ℂ), ((g / 2 : ℝ) : ℂ) * ((w₁ : ℂ) - (w₂ : ℂ) * Complex.I);
     ((g / 2 : ℝ) : ℂ) * ((w₁ : ℂ) + (w₂ : ℂ) * Complex.I), (((-(g * w₃) + g' * b) / 2 : ℝ) : ℂ)]

def heldColumn (v : ℝ) : Fin 2 → ℂ := ![0, (v : ℂ)]

def moveCost (g g' v w₁ w₂ w₃ b : ℝ) : ℝ :=
  ∑ i : Fin 2, Complex.normSq ((columnGen g g' w₁ w₂ w₃ b *ᵥ heldColumn v) i)

theorem rest_formula (g g' v w₁ w₂ w₃ b : ℝ) :
    moveCost g g' v w₁ w₂ w₃ b = g ^ 2 * v ^ 2 * (w₁ ^ 2 + w₂ ^ 2) / 4 + v ^ 2 * (g' * b - g * w₃) ^ 2 / 4 := by
  unfold moveCost columnGen heldColumn
  simp [Fin.sum_univ_two, Matrix.mulVec, dotProduct, Complex.normSq_apply]
  ring

theorem rest_zero_iff (g g' v w₃ b : ℝ) (hv : v ≠ 0) :
    moveCost g g' v 0 0 w₃ b = 0 ↔ g' * b = g * w₃ := by
  rw [rest_formula]
  constructor
  · intro h
    have h1 : v ^ 2 * (g' * b - g * w₃) ^ 2 = 0 := by linarith [h]
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2) hv
    · have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
      linarith
  · intro h
    have : g' * b - g * w₃ = 0 := by linarith
    rw [this]
    ring

theorem light_rests_nowhere (g g' v : ℝ) : moveCost g g' v 0 0 g' g = 0 := by
  rw [rest_formula]; ring

theorem carrier_rests (g g' v : ℝ) :
    moveCost g g' v 1 0 0 0 = g ^ 2 * v ^ 2 / 4 ∧
      moveCost g g' v 0 0 g (-g') = (g ^ 2 + g' ^ 2) * ((g ^ 2 + g' ^ 2) * v ^ 2 / 4) := by
  constructor <;> rw [rest_formula] <;> ring

theorem w_over_z_is_one_minus_share (s_w s_y v : ℝ) (hw : 0 < s_w) (hy : 0 < s_y) (hv : v ≠ 0) :
    ((1 / s_w) * v ^ 2 / 4) / ((1 / s_w + 1 / s_y) * v ^ 2 / 4) = s_y / (s_w + s_y) ∧
      s_y / (s_w + s_y) = 1 - s_w / (s_w + s_y) := by
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hsum : s_w + s_y ≠ 0 := (show (0 : ℝ) < s_w + s_y by linarith).ne'
  have hw' : s_w ≠ 0 := hw.ne'
  have hy' : s_y ≠ 0 := hy.ne'
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem w_over_z_at_the_counts : (4 : ℝ) / (4 + 4) = 1 / 2 := by norm_num

theorem rho_is_one (g g' v : ℝ) (hg : g ≠ 0) (hv : v ≠ 0) :
    (g ^ 2 * v ^ 2 / 4) / ((g ^ 2 + g' ^ 2) * v ^ 2 / 4) / (g ^ 2 / (g ^ 2 + g' ^ 2)) = 1 := by
  have hg2 : 0 < g ^ 2 := lt_of_le_of_ne (sq_nonneg g) (Ne.symm (pow_ne_zero 2 hg))
  have hs : g ^ 2 + g' ^ 2 ≠ 0 := ne_of_gt (by nlinarith [sq_nonneg g'])
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hg2' : g ^ 2 ≠ 0 := hg2.ne'
  field_simp

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
