import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

noncomputable section

def lightStrength (g g' : ℝ) : ℝ := g * g' / Real.sqrt (g ^ 2 + g' ^ 2)

theorem light_reads_the_charge (g g' T₃ Y : ℝ) (hg : 0 < g) (hg' : 0 < g') :
    (g * T₃ * g' + g' * Y * g) / Real.sqrt (g ^ 2 + g' ^ 2) = lightStrength g g' * (T₃ + Y) := by
  unfold lightStrength
  have hs : 0 < Real.sqrt (g ^ 2 + g' ^ 2) := Real.sqrt_pos.2 (by positivity)
  field_simp <;> ring

theorem light_stiffness_is_the_sum (g g' : ℝ) (hg : 0 < g) (hg' : 0 < g') :
    1 / lightStrength g g' ^ 2 = 1 / g ^ 2 + 1 / g' ^ 2 := by
  unfold lightStrength
  have hpos : 0 < g ^ 2 + g' ^ 2 := by positivity
  rw [div_pow, mul_pow, Real.sq_sqrt hpos.le]
  have hg2 : g ^ 2 ≠ 0 := by positivity
  have hg2' : g' ^ 2 ≠ 0 := by positivity
  field_simp <;> ring

theorem weak_share_is_the_angle (g g' : ℝ) (hg : 0 < g) (hg' : 0 < g') :
    (1 / g ^ 2) / (1 / g ^ 2 + 1 / g' ^ 2) = g' ^ 2 / (g ^ 2 + g' ^ 2) := by
  have hg2 : g ^ 2 ≠ 0 := by positivity
  have hg2' : g' ^ 2 ≠ 0 := by positivity
  have hs : g ^ 2 + g' ^ 2 ≠ 0 := by positivity
  field_simp <;> ring

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
