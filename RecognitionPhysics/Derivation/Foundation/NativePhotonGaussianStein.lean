import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianStein

open MeasureTheory ProbabilityTheory
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open scoped ENNReal

theorem hasDerivAt_standardGaussianPDF (x : ℝ) :
    HasDerivAt (fun t : ℝ => (gaussianPDFReal 0 1 t : ℂ))
      (-(x : ℂ) * (gaussianPDFReal 0 1 x : ℂ)) x := by
  have hquad : HasDerivAt (fun t : ℝ => -(t - 0) ^ 2 / (2 * (1 : ℝ))) (-x) x := by
    convert ((((hasDerivAt_id x).sub_const 0).pow 2).neg.div_const 2) using 1 <;>
      norm_num <;> ring
  have hexp := hquad.exp
  have hreal : HasDerivAt (gaussianPDFReal 0 1)
      (-x * gaussianPDFReal 0 1 x) x := by
    convert hexp.const_mul (Real.sqrt (2 * Real.pi * (1 : ℝ)))⁻¹ using 1 <;>
      simp [gaussianPDFReal] <;> ring
  convert hreal.ofReal_comp using 1 <;> push_cast <;> ring

theorem standardGaussian_stein
    (u u' : ℝ → ℂ)
    (hderiv : ∀ x, HasDerivAt u (u' x) x)
    (hu : Integrable u standardGaussian)
    (hu' : Integrable u' standardGaussian)
    (hxu : Integrable (fun x : ℝ => (x : ℂ) * u x) standardGaussian) :
    (∫ x : ℝ, (x : ℂ) * u x ∂standardGaussian) =
      ∫ x : ℝ, u' x ∂standardGaussian := by
  have hvar : (1 : NNReal) ≠ 0 := one_ne_zero
  have hpdf : Measurable (gaussianPDF (0 : ℝ) 1) :=
    measurable_gaussianPDF 0 1
  have hpdf_lt : ∀ᵐ x ∂volume, gaussianPDF (0 : ℝ) 1 x < ∞ :=
    Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top
  have huV : Integrable
      (fun x : ℝ => (gaussianPDFReal 0 1 x : ℂ) * u x) := by
    rw [standardGaussian, gaussianReal_of_var_ne_zero 0 hvar] at hu
    have h := (integrable_withDensity_iff_integrable_smul' hpdf hpdf_lt).mp hu
    simpa only [toReal_gaussianPDF, Complex.real_smul, Complex.ofReal_mul] using h
  have hu'V : Integrable
      (fun x : ℝ => (gaussianPDFReal 0 1 x : ℂ) * u' x) := by
    rw [standardGaussian, gaussianReal_of_var_ne_zero 0 hvar] at hu'
    have h := (integrable_withDensity_iff_integrable_smul' hpdf hpdf_lt).mp hu'
    simpa only [toReal_gaussianPDF, Complex.real_smul, Complex.ofReal_mul] using h
  have hxuV : Integrable
      (fun x : ℝ => (gaussianPDFReal 0 1 x : ℂ) * ((x : ℂ) * u x)) := by
    rw [standardGaussian, gaussianReal_of_var_ne_zero 0 hvar] at hxu
    have h := (integrable_withDensity_iff_integrable_smul' hpdf hpdf_lt).mp hxu
    simpa only [toReal_gaussianPDF, Complex.real_smul, Complex.ofReal_mul] using h
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    hderiv hasDerivAt_standardGaussianPDF
    (by
      convert hxuV.neg using 1
      funext x
      dsimp only [Pi.mul_apply, Pi.neg_apply]
      ring)
    (by simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using hu'V)
    (by simpa only [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using huV)
  have hleft :
      (∫ x : ℝ, (x : ℂ) * u x ∂standardGaussian) =
        ∫ x : ℝ, (gaussianPDFReal 0 1 x : ℂ) * ((x : ℂ) * u x) := by
    simpa only [Complex.real_smul, Complex.ofReal_mul] using
      (integral_gaussianReal_eq_integral_smul
        (E := ℂ) (μ := 0) (v := 1) hvar
        (f := fun x : ℝ => (x : ℂ) * u x))
  have hright :
      (∫ x : ℝ, u' x ∂standardGaussian) =
        ∫ x : ℝ, (gaussianPDFReal 0 1 x : ℂ) * u' x := by
    simpa only [Complex.real_smul, Complex.ofReal_mul] using
      (integral_gaussianReal_eq_integral_smul
        (E := ℂ) (μ := 0) (v := 1) hvar (f := u'))
  rw [hleft, hright]
  calc
    (∫ x : ℝ, (gaussianPDFReal 0 1 x : ℂ) * ((x : ℂ) * u x)) =
        ∫ x : ℝ, -(u x *
          (-(x : ℂ) * (gaussianPDFReal 0 1 x : ℂ))) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring
    _ = -(∫ x : ℝ, u x *
          (-(x : ℂ) * (gaussianPDFReal 0 1 x : ℂ))) := by rw [integral_neg]
    _ = ∫ x : ℝ, u' x * (gaussianPDFReal 0 1 x : ℂ) := by
      rw [hibp, neg_neg]
    _ = ∫ x : ℝ, (gaussianPDFReal 0 1 x : ℂ) * u' x := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring

theorem standardGaussian_ou_pairing
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (y y' y'' z z' z'' : ℝ → E)
    (hy : ∀ x, HasDerivAt y (y' x) x)
    (hy' : ∀ x, HasDerivAt y' (y'' x) x)
    (hz : ∀ x, HasDerivAt z (z' x) x)
    (hz' : ∀ x, HasDerivAt z' (z'' x) x)
    (hypz : Integrable (fun x => inner ℂ (y' x) (z x)) standardGaussian)
    (hyppz : Integrable (fun x => inner ℂ (y'' x) (z x)) standardGaussian)
    (hypzp : Integrable (fun x => inner ℂ (y' x) (z' x)) standardGaussian)
    (hxypz : Integrable
      (fun x : ℝ => (x : ℂ) * inner ℂ (y' x) (z x)) standardGaussian)
    (hyzp : Integrable (fun x => inner ℂ (y x) (z' x)) standardGaussian)
    (hyzpp : Integrable (fun x => inner ℂ (y x) (z'' x)) standardGaussian)
    (hxyzp : Integrable
      (fun x : ℝ => (x : ℂ) * inner ℂ (y x) (z' x)) standardGaussian) :
    (∫ x : ℝ, inner ℂ
        (-y'' x + (x : ℂ) • y' x) (z x) ∂standardGaussian) =
      ∫ x : ℝ, inner ℂ (y x)
        (-z'' x + (x : ℂ) • z' x) ∂standardGaussian := by
  have hs1 := standardGaussian_stein
    (fun x => inner ℂ (y' x) (z x))
    (fun x => inner ℂ (y' x) (z' x) + inner ℂ (y'' x) (z x))
    (fun x => (hy' x).inner ℂ (hz x))
    hypz (hypzp.add hyppz) hxypz
  have hs2 := standardGaussian_stein
    (fun x => inner ℂ (y x) (z' x))
    (fun x => inner ℂ (y x) (z'' x) + inner ℂ (y' x) (z' x))
    (fun x => (hy x).inner ℂ (hz' x))
    hyzp (hyzpp.add hypzp) hxyzp
  calc
    (∫ x : ℝ, inner ℂ
        (-y'' x + (x : ℂ) • y' x) (z x) ∂standardGaussian) =
        ∫ x : ℝ, -inner ℂ (y'' x) (z x) +
          (x : ℂ) * inner ℂ (y' x) (z x) ∂standardGaussian := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [inner_add_left, inner_neg_left, inner_smul_left,
          Complex.conj_ofReal]
    _ = -(∫ x : ℝ, inner ℂ (y'' x) (z x) ∂standardGaussian) +
          ∫ x : ℝ, (x : ℂ) * inner ℂ (y' x) (z x) ∂standardGaussian := by
      simpa only [Pi.neg_apply, integral_neg] using
        integral_add hyppz.neg hxypz
    _ = ∫ x : ℝ, inner ℂ (y' x) (z' x) ∂standardGaussian := by
      rw [hs1, integral_add hypzp hyppz]
      abel
    _ = -(∫ x : ℝ, inner ℂ (y x) (z'' x) ∂standardGaussian) +
        ∫ x : ℝ, (x : ℂ) * inner ℂ (y x) (z' x) ∂standardGaussian := by
      rw [hs2, integral_add hyzpp hypzp]
      abel
    _ = ∫ x : ℝ, -inner ℂ (y x) (z'' x) +
        (x : ℂ) * inner ℂ (y x) (z' x) ∂standardGaussian := by
      symm
      simpa only [Pi.neg_apply, integral_neg] using
        integral_add hyzpp.neg hxyzp
    _ = ∫ x : ℝ, inner ℂ (y x)
        (-z'' x + (x : ℂ) • z' x) ∂standardGaussian := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [inner_add_right, inner_neg_right, inner_smul_right]

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianStein
end
