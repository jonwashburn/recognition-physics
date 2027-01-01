import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianCharacter
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCharacterUniqueness

open MeasureTheory NativePhotonGaussianCharacter
open scoped ENNReal ComplexConjugate

variable {μ : Measure ℝ}

theorem integrable_character_mul {f : ℝ → ℂ} (hf : Integrable f μ) (t : ℝ) :
    Integrable (fun x => character t x * f x) μ :=
  hf.bdd_mul (character_continuous t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (character_norm t x).le)

theorem charFun_withDensity_ofReal {g : ℝ → ℝ} (hg : Integrable g μ) (t : ℝ) :
    charFun (μ.withDensity fun x => ENNReal.ofReal (g x)) t =
      ∫ x, character t x * (max (g x) 0 : ℝ) ∂μ := by
  rw [charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul₀
      (by fun_prop) (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal']
    simp only [character, Complex.real_smul]
    rw [mul_comm]
    congr 2
    ring

theorem real_ae_zero_of_character_integrals [SigmaFinite μ]
    {g : ℝ → ℝ} (hg : Integrable g μ)
    (hz : ∀ t : ℝ, ∫ x, character t x * (g x : ℂ) ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  letI := isFiniteMeasure_withDensity_ofReal hg.2
  letI := isFiniteMeasure_withDensity_ofReal hg.neg.2
  have he : (μ.withDensity fun x => ENNReal.ofReal (g x)) =
      μ.withDensity (fun x => ENNReal.ofReal (-g x)) := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_withDensity_ofReal hg,
      charFun_withDensity_ofReal (show Integrable (fun x => -g x) μ from hg.neg)]
    apply sub_eq_zero.mp
    calc
      _ = ∫ x, character t x * (max (g x) 0 : ℝ) -
          character t x * (max (-g x) 0 : ℝ) ∂μ :=
        (integral_sub (integrable_character_mul hg.pos_part.ofReal t)
          (integrable_character_mul hg.neg_part.ofReal t)).symm
      _ = 0 := ?_
    convert hz t using 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [← mul_sub, ← Complex.ofReal_sub]
      congr 2
      rcases le_total 0 (g x) with hp | hn
      · simp [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)]
      · simp [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)]
  have hd : (fun x => ENNReal.ofReal (g x)) =ᵐ[μ]
      fun x => ENNReal.ofReal (-g x) :=
    (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).mp he
  filter_upwards [hd] with x hx
  have h := congrArg ENNReal.toReal hx
  simp only [ENNReal.toReal_ofReal'] at h
  change g x = 0
  rcases le_total 0 (g x) with hp | hn
  · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)] at h
    exact h
  · rw [max_eq_right hn, max_eq_left (neg_nonneg.mpr hn)] at h
    linarith

theorem character_neg_conj (t x : ℝ) : conj (character (-t) x) = character t x := by
  simp only [character, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  ring

theorem complex_ae_zero_of_character_integrals [SigmaFinite μ]
    {f : ℝ → ℂ} (hf : Integrable f μ)
    (hz : ∀ t : ℝ, ∫ x, character t x * f x ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  have hc (t : ℝ) : ∫ x, character t x * conj (f x) ∂μ = 0 := by
    calc
      _ = ∫ x, conj (character (-t) x * f x) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp only
          rw [map_mul, character_neg_conj]
      _ = 0 := by rw [integral_conj, hz]; simp
  have hci : Integrable (fun x => conj (f x)) μ :=
    hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
      (Filter.Eventually.of_forall fun x => by simp)
  have hr (t : ℝ) : ∫ x, character t x * ((f x).re : ℂ) ∂μ = 0 := by
    simp_rw [Complex.re_eq_add_conj, ← mul_div_assoc, mul_add]
    rw [integral_div, integral_add (integrable_character_mul hf t)
      (integrable_character_mul hci t), hz, hc]
    simp
  have hi (t : ℝ) : ∫ x, character t x * ((f x).im : ℂ) ∂μ = 0 := by
    simp_rw [Complex.im_eq_sub_conj, ← mul_div_assoc, mul_sub]
    rw [integral_div, integral_sub (integrable_character_mul hf t)
      (integrable_character_mul hci t), hz, hc]
    simp
  have hre := real_ae_zero_of_character_integrals hf.re hr
  have him := real_ae_zero_of_character_integrals hf.im hi
  filter_upwards [hre, him] with x hx hy
  apply Complex.ext <;> assumption

end RecognitionPhysics.Derivation.Foundation.NativePhotonCharacterUniqueness
