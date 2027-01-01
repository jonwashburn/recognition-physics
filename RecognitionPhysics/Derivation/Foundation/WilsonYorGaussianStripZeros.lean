import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianRectangleAnalytic
import Mathlib.Analysis.SpecialFunctions.Arcosh

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianStripZeros

open Complex Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
noncomputable section

private theorem denominator_strip_re {x u v : ℝ} :
    (denominator x ((u : ℂ) + (v : ℂ) * I)).re =
      Real.cosh (2 * u) * Real.cos (2 * v) + Real.cosh (2 * x) := by
  unfold denominator
  rw [show (2 : ℂ) * ((u : ℂ) + (v : ℂ) * I) =
      ((2 * u : ℝ) : ℂ) + ((2 * v : ℝ) : ℂ) * I by push_cast; ring]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  try rw [show (↑u : ℂ) * 2 = ((u * 2 : ℝ) : ℂ) by push_cast; ring,
    show (↑v : ℂ) * 2 = ((v * 2 : ℝ) : ℂ) by push_cast; ring,
    show (↑x : ℂ) * 2 = ((x * 2 : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  have hx : (Complex.cosh (2 * (x : ℂ))).re = Real.cosh (2 * x) := by
    rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring]
    exact Complex.cosh_ofReal_re _
  rw [hx]

private theorem denominator_strip_im {x u v : ℝ} :
    (denominator x ((u : ℂ) + (v : ℂ) * I)).im =
      Real.sinh (2 * u) * Real.sin (2 * v) := by
  unfold denominator
  rw [show (2 : ℂ) * ((u : ℂ) + (v : ℂ) * I) =
      ((2 * u : ℝ) : ℂ) + ((2 * v : ℝ) : ℂ) * I by push_cast; ring]
  rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I]
  try rw [show (↑u : ℂ) * 2 = ((u * 2 : ℝ) : ℂ) by push_cast; ring,
    show (↑v : ℂ) * 2 = ((v * 2 : ℝ) : ℂ) by push_cast; ring,
    show (↑x : ℂ) * 2 = ((x * 2 : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.sinh_ofReal_re, Complex.sinh_ofReal_im,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  have hx : (Complex.cosh (2 * (x : ℂ))).im = 0 := by
    rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; ring]
    exact Complex.cosh_ofReal_im _
  rw [hx]
  ring

private theorem cosh_two_real_ge_one (u : ℝ) : 1 ≤ Real.cosh (2 * u) := by
  have h := Real.one_le_cosh (2 * u)
  exact h

private theorem denominator_strip_zero_classification
    {x u v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi / 2)
    (hzero : denominator x ((u : ℂ) + (v : ℂ) * I) = 0) :
    v = Real.pi / 2 ∧ (u = x ∨ u = -x) := by
  have hre := congrArg Complex.re hzero
  have him := congrArg Complex.im hzero
  rw [denominator_strip_re] at hre
  rw [denominator_strip_im] at him
  rcases eq_or_lt_of_le hv0 with hvzero | hvpos
  · subst v
    have hreal : Real.cosh (2 * u) + Real.cosh (2 * x) = 0 := by
      have htwo : 2 * (0 : ℝ) = 0 := by ring
      rw [htwo, Real.cos_zero] at hre
      simpa using hre
    linarith [Real.cosh_pos (2 * u), Real.cosh_pos (2 * x)]
  · rcases lt_or_eq_of_le hvpi with hvlt | hvtop
    · have hsin : 0 < Real.sin (2 * v) := by
        apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]
      have hu : Real.sinh (2 * u) = 0 := by
        apply (mul_eq_zero.mp (by simpa using him)).resolve_right
        exact hsin.ne'
      have hu0 : u = 0 := by
        have := (Real.sinh_eq_zero).mp hu
        linarith
      subst u
      have hreal : Real.cos (2 * v) + Real.cosh (2 * x) = 0 := by
        simpa [Real.cosh_zero] using hre
      have hcosh : 1 ≤ Real.cosh (2 * x) := Real.one_le_cosh _
      have hcos : Real.cos (2 * v) ≤ -1 := by linarith
      have hcoslow := Real.neg_one_le_cos (2 * v)
      have hcos_eq : Real.cos (2 * v) = -1 := le_antisymm hcos hcoslow
      have htrig := Real.sin_sq_add_cos_sq (2 * v)
      nlinarith [sq_pos_of_pos hsin]
    · subst v
      have htwo : 2 * (Real.pi / 2) = Real.pi := by ring
      rw [htwo, Real.cos_pi] at hre
      have hreal : -Real.cosh (2 * u) + Real.cosh (2 * x) = 0 := by
        simpa using hre
      have hcu : Real.cosh (2 * u) = Real.cosh (2 * x) := by linarith
      have habs : |2 * u| = |2 * x| := by
        have hnonu : 0 ≤ |2 * u| := abs_nonneg _
        have hnonx : 0 ≤ |2 * x| := abs_nonneg _
        have hcu' : Real.cosh |2 * u| = Real.cosh |2 * x| := by
          calc
            Real.cosh |2 * u| = Real.cosh (2 * u) := Real.cosh_abs _
            _ = Real.cosh (2 * x) := hcu
            _ = Real.cosh |2 * x| := (Real.cosh_abs _).symm
        exact Real.cosh_injOn hnonu hnonx hcu'
      have hor : 2 * u = 2 * x ∨ 2 * u = -(2 * x) := abs_eq_abs.mp habs
      constructor
      · rfl
      · rcases hor with hor | hor
        · left; linarith
        · right; linarith

theorem denominator_ne_zero_on_open_upper_strip
    {x u v : ℝ} (hv0 : 0 < v) (hvpi : v < Real.pi / 2) :
    denominator x ((u : ℂ) + (v : ℂ) * I) ≠ 0 := by
  intro h
  obtain ⟨hv, _⟩ := denominator_strip_zero_classification (le_of_lt hv0)
    (le_of_lt hvpi) h
  linarith [Real.pi_pos]

theorem denominator_zero_on_closed_upper_strip_iff
    {x u v : ℝ} (hv0 : 0 ≤ v) (hvpi : v ≤ Real.pi / 2) :
    denominator x ((u : ℂ) + (v : ℂ) * I) = 0 ↔
      v = Real.pi / 2 ∧ (u = x ∨ u = -x) := by
  constructor
  · exact denominator_strip_zero_classification hv0 hvpi
  · rintro ⟨hv, hu | hu⟩
    · have hz : ((u : ℂ) + (v : ℂ) * I) = polePlus x := by
        apply Complex.ext
        · simp [polePlus, hu]
        · simp [polePlus, hv]
      rw [hz]
      exact denominator_polePlus x
    · have hz : ((u : ℂ) + (v : ℂ) * I) = poleMinus x := by
        apply Complex.ext
        · simp [poleMinus, hu]
        · simp [poleMinus, hv]
      rw [hz]
      exact denominator_poleMinus x

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianStripZeros
