import RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyFourier
import Mathlib.Analysis.Fourier.Inversion

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorFourierInversion

open MeasureTheory
open Real
open Filter Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyFourier
open scoped Topology ComplexConjugate FourierTransform RealInnerProductSpace
noncomputable section

private def expAbs (a : ℝ) (x : ℝ) : ℂ := Complex.exp (-a * |x|)

private lemma expAbs_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (expAbs a) := by
  have hIic : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Iic 0) :=
    integrableOn_exp_mul_Iic ha 0
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hIic' : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Iic 0) := by
    apply hIic.congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (mem_Iic.mp hx)]
  have hIoi' : IntegrableOn (fun x : ℝ => Real.exp (-a * |x|)) (Ioi 0) := by
    apply hIoi.congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [abs_of_nonneg (le_of_lt (mem_Ioi.mp hx))]
  have hnorm : Integrable (fun x : ℝ => Real.exp (-a * |x|)) :=
    by
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
      exact ⟨hIic', hIoi'⟩
  refine Integrable.mono (f := expAbs a) (g := fun x : ℝ => Real.exp (-a * |x|))
    hnorm ?_ ?_
  · unfold expAbs
    fun_prop
  · filter_upwards [] with x
    simp [expAbs, Complex.norm_exp, Real.norm_eq_abs]

private lemma expAbs_continuous {a : ℝ} : Continuous (expAbs a) := by
  unfold expAbs
  fun_prop

theorem fourierInv_fourier_expAbs {a : ℝ} (ha : 0 < a) (r : ℝ) :
    𝓕⁻ (𝓕 (expAbs a)) r = expAbs a r := by
  apply (expAbs_integrable ha).fourierInv_fourier_eq
    (fourier_expAbs_integrable ha)
  exact (expAbs_continuous.continuousAt)

theorem fourierInv_cauchy_integral {a : ℝ} (ha : 0 < a) (r : ℝ) :
    (∫ ξ : ℝ,
      Complex.exp ((↑(2 * Real.pi * ⟪ξ, r⟫) * Complex.I)) •
        ((2 * a : ℂ) / (a ^ 2 + (2 * Real.pi * ξ) ^ 2))) =
      expAbs a r := by
  calc
    (∫ ξ : ℝ,
      Complex.exp ((↑(2 * Real.pi * ⟪ξ, r⟫) * Complex.I)) •
        ((2 * a : ℂ) / (a ^ 2 + (2 * Real.pi * ξ) ^ 2))) =
        ∫ ξ : ℝ,
          Complex.exp ((↑(2 * Real.pi * ⟪ξ, r⟫) * Complex.I)) •
            𝓕 (expAbs a) ξ := by
      apply integral_congr_ae
      filter_upwards [] with ξ
      symm
      change _ • 𝓕 (fun x : ℝ => Complex.exp (-a * |x|)) ξ = _
      rw [fourier_expAbs_explicit ha ξ]
    _ = 𝓕⁻ (𝓕 (expAbs a)) r := by
      rw [Real.fourierInv_eq']
    _ = expAbs a r := fourierInv_fourier_expAbs ha r

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorFourierInversion
