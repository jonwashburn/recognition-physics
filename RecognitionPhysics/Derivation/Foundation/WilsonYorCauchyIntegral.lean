import RecognitionPhysics.Derivation.Foundation.WilsonYorFourierInversion

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyIntegral

open MeasureTheory
open Real
open Filter Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorFourierInversion
open scoped Topology ComplexConjugate FourierTransform RealInnerProductSpace
noncomputable section

private def expAbs (a : ℝ) (x : ℝ) : ℂ := Complex.exp (-a * |x|)

private def cauchyKernel (a r y : ℝ) : ℂ :=
  Complex.exp ((↑(y * r) * Complex.I)) •
    ((2 * a : ℂ) / (a ^ 2 + y ^ 2))

private def cauchyReal (a y : ℝ) : ℝ := 2 * a / (a ^ 2 + y ^ 2)

private lemma cauchyReal_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (cauchyReal a) := by
  have hbase : Integrable (fun z : ℝ => (1 + z ^ 2)⁻¹) :=
    integrable_inv_one_add_sq
  have hscaled : Integrable (fun y : ℝ => (1 + ((1 / a) * y) ^ 2)⁻¹) := by
    have hc : (1 / a : ℝ) ≠ 0 := by positivity
    simpa [mul_comm] using hbase.comp_mul_left' hc
  have hmul : Integrable (fun y : ℝ => (2 * a) / a ^ 2 *
      (1 + ((1 / a) * y) ^ 2)⁻¹) := hscaled.const_mul ((2 * a) / a ^ 2)
  apply hmul.congr
  filter_upwards [] with y
  simp only [cauchyReal]
  have hden : 0 < a ^ 2 + y ^ 2 := by positivity
  field_simp [ha.ne', hden.ne']

private lemma cauchyKernel_integrable {a : ℝ} (ha : 0 < a) (r : ℝ) :
    Integrable (cauchyKernel a r) := by
  refine Integrable.mono (f := cauchyKernel a r) (g := cauchyReal a)
    (cauchyReal_integrable ha) ?_ ?_
  · unfold cauchyKernel
    fun_prop
  · filter_upwards [] with y
    have hden : 0 < a ^ 2 + y ^ 2 := by positivity
    dsimp [cauchyKernel, cauchyReal]
    simp only [Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, norm_div]
    have hdenC : (↑a ^ 2 + ↑y ^ 2 : ℂ) = ((a ^ 2 + y ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    have hnormden : ‖(↑a ^ 2 + ↑y ^ 2 : ℂ)‖ = a ^ 2 + y ^ 2 := by
      rw [hdenC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden]
    rw [hnormden]
    have hnonneg : 0 ≤ 2 * a / (a ^ 2 + y ^ 2) := by positivity
    rw [abs_of_nonneg hnonneg]
    rw [show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ha]
    simp

theorem cauchyKernel_integral {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (∫ y : ℝ, cauchyKernel a r y) =
      (2 * Real.pi : ℂ) * expAbs a r := by
  let g : ℝ → ℂ := cauchyKernel a r
  have hscale := Measure.integral_comp_mul_left g (2 * Real.pi)
  have hscale' :
      (∫ ξ : ℝ, g ((2 * Real.pi) * ξ)) =
        (1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, g y) := by
    rw [hscale]
    rw [abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [Complex.real_smul]
    congr 1
    norm_num
  have hmatch :
      (∫ ξ : ℝ, g ((2 * Real.pi) * ξ)) =
        (∫ ξ : ℝ,
          Complex.exp ((↑(2 * Real.pi * ⟪ξ, r⟫) * Complex.I)) •
            ((2 * a : ℂ) / (a ^ 2 + (2 * Real.pi * ξ) ^ 2))) := by
    apply integral_congr_ae
    filter_upwards [] with ξ
    dsimp [g, cauchyKernel]
    congr 1
    · congr 1
      push_cast
      simp [RCLike.inner_apply]
      ring
    · congr 2 <;> push_cast <;> ring
  have hscaled :
      (1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, g y) = expAbs a r := by
    rw [← hscale', hmatch]
    exact fourierInv_cauchy_integral ha r
  calc
    (∫ y : ℝ, g y) = (2 * Real.pi : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, g y)) := by
      field_simp
    _ = (2 * Real.pi : ℂ) * expAbs a r := by rw [hscaled]

theorem cauchyCosine_integral {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (∫ y : ℝ, Real.cos (y * r) * (2 * a / (a ^ 2 + y ^ 2))) =
      2 * Real.pi * Real.exp (-a * |r|) := by
  have hcomplex := cauchyKernel_integral ha r
  have hkernel := cauchyKernel_integrable ha r
  apply_fun Complex.re at hcomplex
  have hreal :
      (∫ y : ℝ, (cauchyKernel a r y).re) =
        (2 * Real.pi * expAbs a r).re := by
    calc
      (∫ y : ℝ, (cauchyKernel a r y).re) =
          (∫ y : ℝ, cauchyKernel a r y).re := integral_re hkernel
      _ = (2 * Real.pi * expAbs a r).re := hcomplex
  have hpoint (y : ℝ) :
      (cauchyKernel a r y).re =
        Real.cos (y * r) * (2 * a / (a ^ 2 + y ^ 2)) := by
    unfold cauchyKernel
    have hfrac :
        ((2 * a : ℂ) / (a ^ 2 + y ^ 2)) =
          ((2 * a / (a ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      push_cast
      rfl
    change (Complex.exp (↑(y * r) * Complex.I) *
      ((2 * a : ℂ) / (a ^ 2 + y ^ 2))).re = _
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    have hfrac_re :
        ((2 * a : ℂ) / (a ^ 2 + y ^ 2)).re =
          2 * a / (a ^ 2 + y ^ 2) := by
      rw [hfrac]
      rfl
    have hfrac_im :
        ((2 * a : ℂ) / (a ^ 2 + y ^ 2)).im = 0 := by
      rw [hfrac]
      rfl
    rw [hfrac_re, hfrac_im]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)] at hreal
  have hright :
      (2 * Real.pi * expAbs a r).re =
        2 * Real.pi * Real.exp (-a * |r|) := by
    simp [expAbs, Complex.exp_re, Complex.ofReal_mul]
  rw [hright] at hreal
  exact hreal

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyIntegral
