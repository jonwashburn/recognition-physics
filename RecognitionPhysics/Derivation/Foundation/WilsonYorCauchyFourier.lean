import RecognitionPhysics.Derivation.Foundation.WilsonYorContourEndpoint
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyFourier

open MeasureTheory
open Real
open Filter Set
open scoped Topology ComplexConjugate FourierTransform RealInnerProductSpace
noncomputable section

private def expAbs (a : ℝ) (x : ℝ) : ℂ := Complex.exp (-a * |x|)

private def expAbsOsc (a w : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-a * |x|) * Complex.exp (-Complex.I * w * x)

private def expAbsNorm (a : ℝ) (x : ℝ) : ℝ := Real.exp (-a * |x|)

private lemma expAbsOsc_measurable (a w : ℝ) :
    AEStronglyMeasurable (expAbsOsc a w) := by
  unfold expAbsOsc
  fun_prop

private lemma expAbsNorm_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (expAbsNorm a) := by
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Iic 0) :=
    integrableOn_exp_mul_Iic ha 0
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hIic' : IntegrableOn (expAbsNorm a) (Iic 0) := by
    apply hIic.congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [expAbsNorm, abs_of_nonpos (mem_Iic.mp hx)]
  have hIoi' : IntegrableOn (expAbsNorm a) (Ioi 0) := by
    apply hIoi.congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [expAbsNorm, abs_of_nonneg (le_of_lt (mem_Ioi.mp hx))]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨hIic', hIoi'⟩

private lemma expAbsOsc_integrable {a w : ℝ} (ha : 0 < a) :
    Integrable (expAbsOsc a w) := by
  refine Integrable.mono (f := expAbsOsc a w) (g := expAbsNorm a)
    (expAbsNorm_integrable ha) (expAbsOsc_measurable a w) ?_
  filter_upwards [] with x
  simpa [expAbsOsc, expAbsNorm, Complex.norm_exp, Real.norm_eq_abs]

private lemma expAbsOsc_Iic {a w : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Iic 0, expAbsOsc a w x) =
      1 / (a - Complex.I * w) := by
  have hcoef : 0 < (a - Complex.I * w).re := by simpa
  have h := integral_exp_mul_complex_Iic (a := a - Complex.I * w) hcoef 0
  calc
    (∫ x : ℝ in Iic 0, expAbsOsc a w x) =
        ∫ x : ℝ in Iic 0, Complex.exp ((a - Complex.I * w) * x) := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro x hx
      simp only [expAbsOsc, expAbs, abs_of_nonpos (mem_Iic.mp hx)]
      rw [← Complex.exp_add]
      push_cast
      congr 1 <;> ring
    _ = 1 / (a - Complex.I * w) := by simpa using h

private lemma expAbsOsc_Ioi {a w : ℝ} (ha : 0 < a) :
    (∫ x : ℝ in Ioi 0, expAbsOsc a w x) =
      1 / (a + Complex.I * w) := by
  have hcoef : (-a - Complex.I * w).re < 0 := by simpa
  have h := integral_exp_mul_complex_Ioi (a := -a - Complex.I * w) hcoef 0
  calc
    (∫ x : ℝ in Ioi 0, expAbsOsc a w x) =
        ∫ x : ℝ in Ioi 0, Complex.exp ((-a - Complex.I * w) * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      simp only [expAbsOsc, expAbs, abs_of_nonneg (le_of_lt (mem_Ioi.mp hx))]
      rw [← Complex.exp_add]
      push_cast
      congr 1 <;> ring
    _ = 1 / (a + Complex.I * w) := by
      rw [h]
      simp
      have hz : (-a - Complex.I * w : ℂ) ≠ 0 := by
        intro hz
        have hr := congrArg Complex.re hz
        simp at hr
        linarith
      have hy : (a + Complex.I * w : ℂ) ≠ 0 := by
        intro hy
        have hr := congrArg Complex.re hy
        simp at hr
        linarith
      field_simp [hz, hy]
      ring

theorem integral_exp_abs_osc {a w : ℝ} (ha : 0 < a) :
    (∫ x : ℝ, expAbsOsc a w x) =
      (2 * a : ℂ) / (a ^ 2 + w ^ 2) := by
  have hIic := expAbsOsc_Iic (w := w) ha
  have hIoi := expAbsOsc_Ioi (w := w) ha
  have hsplit := setIntegral_union (f := expAbsOsc a w) (μ := volume)
    (s := Iic (0 : ℝ)) (t := Ioi (0 : ℝ))
    (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    (expAbsOsc_integrable (w := w) ha).integrableOn
    (expAbsOsc_integrable (w := w) ha).integrableOn
  rw [Iic_union_Ioi] at hsplit
  calc
    (∫ x : ℝ, expAbsOsc a w x) = ∫ x : ℝ in univ, expAbsOsc a w x :=
      setIntegral_univ.symm
    _ = (∫ x : ℝ in Iic 0, expAbsOsc a w x) +
        ∫ x : ℝ in Ioi 0, expAbsOsc a w x := hsplit
    _ = (2 * a : ℂ) / (a ^ 2 + w ^ 2) := by
      rw [hIic, hIoi]
      have h₁ : (a - Complex.I * w : ℂ) ≠ 0 := by
        intro hzero
        have hr := congrArg Complex.re hzero
        simp at hr
        linarith
      have h₂ : (a + Complex.I * w : ℂ) ≠ 0 := by
        intro hzero
        have hr := congrArg Complex.re hzero
        simp at hr
        linarith
      have hden : (a ^ 2 + w ^ 2 : ℂ) ≠ 0 := by
        intro hzero
        have hzero' : ((a ^ 2 + w ^ 2 : ℝ) : ℂ) = 0 := by
          simpa [Complex.ofReal_add, Complex.ofReal_pow] using hzero
        have hr := congrArg Complex.re hzero'
        norm_num [pow_two, Complex.mul_re, Complex.add_re] at hr
        nlinarith [sq_nonneg w]
      field_simp [h₁, h₂, hden]
      ring_nf
      simp [Complex.I_mul_I]

theorem fourier_expAbs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (expAbs a) ξ =
      (2 * a : ℂ) / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) := by
  rw [Real.fourier_eq']
  calc
    (∫ x : ℝ,
        Complex.exp ((↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I)) • expAbs a x) =
        ∫ x : ℝ, expAbsOsc a (2 * Real.pi * ξ) x := by
      apply integral_congr_ae
      filter_upwards [] with x
      simp [smul_eq_mul, expAbsOsc, expAbs, RCLike.inner_apply]
      rw [mul_comm]
      congr 1
      push_cast
      ring
    _ = (2 * a : ℂ) / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) := by
      simpa using (integral_exp_abs_osc (w := 2 * Real.pi * ξ) ha)

theorem fourier_expAbs_explicit {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ => Complex.exp (-a * |x|)) ξ =
      (2 * a : ℂ) / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) := by
  change 𝓕 (expAbs a) ξ = _
  exact fourier_expAbs ha ξ

private def cauchyRational (a : ℝ) (ξ : ℝ) : ℝ :=
  2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2)

private lemma cauchyRational_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (cauchyRational a) := by
  have hbase : Integrable (fun y : ℝ => (1 + y ^ 2)⁻¹) :=
    integrable_inv_one_add_sq
  have hscaled : Integrable (fun ξ : ℝ => (1 + ((2 * Real.pi / a) * ξ) ^ 2)⁻¹) := by
    have hc : (2 * Real.pi / a : ℝ) ≠ 0 := by positivity
    simpa [mul_comm] using hbase.comp_mul_left' hc
  have hmul : Integrable (fun ξ : ℝ => (2 / a) *
      (1 + ((2 * Real.pi / a) * ξ) ^ 2)⁻¹) := hscaled.const_mul (2 / a)
  apply hmul.congr
  filter_upwards [] with ξ
  simp only [cauchyRational]
  have hden : 0 < a ^ 2 + (2 * Real.pi * ξ) ^ 2 := by positivity
  field_simp [ha.ne', hden.ne']

theorem fourier_expAbs_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (𝓕 (expAbs a)) := by
  have hreal : Integrable (fun ξ : ℝ => cauchyRational a ξ) :=
    cauchyRational_integrable ha
  have hc : Integrable (fun ξ : ℝ =>
      ((cauchyRational a ξ : ℝ) : ℂ)) := hreal.ofReal
  apply hc.congr
  filter_upwards [] with ξ
  rw [fourier_expAbs ha ξ]
  simp [cauchyRational]

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyFourier
