import RecognitionPhysics.Derivation.Foundation.WilsonFiniteCharacterExpansion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

namespace RecognitionPhysics.Derivation.Foundation.WilsonFiniteGibbsLaw

open MeasureTheory
open scoped BigOperators ENNReal
open WilsonFiniteCharacterExpansion
noncomputable section

variable {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]

def action (A : P → E → ℤ) (β : P → ℝ) (x : E → Phase) : ℝ :=
  ∑ p, β p * (1 - (fourier 1 (flux A x p)).re)

def weight (A : P → E → ℤ) (β : P → ℝ) (x : E → Phase) : ℝ :=
  Real.exp (-action A β x)

def partition (A : P → E → ℤ) (β : P → ℝ) : ℝ :=
  ∫ x, weight A β x ∂linkHaar

@[fun_prop] theorem continuous_weight (A : P → E → ℤ) (β : P → ℝ) :
    Continuous (weight A β) := by
  unfold weight action
  fun_prop

theorem integrable_weight (A : P → E → ℤ) (β : P → ℝ) :
    Integrable (weight A β) linkHaar :=
  (continuous_weight A β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem action_bounds (A : P → E → ℤ) (β : P → ℝ)
    (hβ : ∀ p, 0 ≤ β p) (x : E → Phase) :
    0 ≤ action A β x ∧ action A β x ≤ 2 * ∑ p, β p := by
  have hc (p : P) : |(fourier 1 (flux A x p)).re| ≤ 1 := by
    calc
      _ ≤ ‖fourier 1 (flux A x p)‖ := Complex.abs_re_le_norm _
      _ = 1 := Circle.norm_coe _
  constructor
  · exact Finset.sum_nonneg (fun p _ => mul_nonneg (hβ p)
      (by linarith [(abs_le.mp (hc p)).2]))
  · calc
      action A β x ≤ ∑ p, 2 * β p := by
        apply Finset.sum_le_sum
        intro p _
        have h := mul_le_mul_of_nonneg_left
          (show 1 - (fourier 1 (flux A x p)).re ≤ 2 by
            linarith [(abs_le.mp (hc p)).1]) (hβ p)
        simpa only [mul_comm] using h
      _ = _ := (Finset.mul_sum _ _ _).symm

theorem partition_bounds (A : P → E → ℤ) (β : P → ℝ) (hβ : ∀ p, 0 ≤ β p) :
    Real.exp (-2 * ∑ p, β p) ≤ partition A β ∧ partition A β ≤ 1 := by
  have hi := integrable_weight A β
  constructor
  · calc
      _ = ∫ _x : E → Phase, Real.exp (-2 * ∑ p, β p) ∂linkHaar := by
        rw [integral_const, probReal_univ, one_smul]
      _ ≤ _ := integral_mono (integrable_const _) hi (fun x => by
        apply Real.exp_le_exp.mpr
        linarith [(action_bounds A β hβ x).2])
  · calc
      partition A β ≤ ∫ _x : E → Phase, (1 : ℝ) ∂linkHaar :=
        integral_mono hi (integrable_const _) (fun x => by
          rw [weight, Real.exp_le_one_iff]
          linarith [(action_bounds A β hβ x).1])
      _ = _ := by rw [integral_const, probReal_univ, one_smul]

theorem partition_pos (A : P → E → ℤ) (β : P → ℝ) (hβ : ∀ p, 0 ≤ β p) :
    0 < partition A β :=
  lt_of_lt_of_le (Real.exp_pos _) (partition_bounds A β hβ).1

def gibbsLaw (A : P → E → ℤ) (β : P → ℝ) : Measure (E → Phase) :=
  linkHaar.withDensity (fun x => ENNReal.ofReal (weight A β x / partition A β))

theorem gibbsLaw_probability (A : P → E → ℤ) (β : P → ℝ) (hβ : ∀ p, 0 ≤ β p) :
    IsProbabilityMeasure (gibbsLaw A β) := by
  have hp := partition_pos A β hβ
  have hi : Integrable (fun x => weight A β x / partition A β) linkHaar :=
    (integrable_weight A β).div_const _
  have hn : 0 ≤ᵐ[linkHaar] (fun x => weight A β x / partition A β) :=
    ae_of_all _ (fun x => div_nonneg (Real.exp_pos _).le hp.le)
  have he : (∫ x, weight A β x / partition A β ∂linkHaar) = 1 := by
    rw [integral_div]
    exact div_self hp.ne'
  apply isProbabilityMeasure_iff.mpr
  rw [gibbsLaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, he, ENNReal.ofReal_one]

theorem gibbsLaw_integral (A : P → E → ℤ) (β : P → ℝ) (hβ : ∀ p, 0 ≤ β p)
    (f : (E → Phase) → ℝ) :
    (∫ x, f x ∂gibbsLaw A β) =
      ∫ x, f x * (weight A β x / partition A β) ∂linkHaar := by
  have hp := partition_pos A β hβ
  have hm : AEMeasurable (fun x => ENNReal.ofReal (weight A β x / partition A β)) linkHaar :=
    (((continuous_weight A β).div_const _).measurable.ennreal_ofReal).aemeasurable
  have ht : ∀ᵐ x ∂linkHaar, ENNReal.ofReal (weight A β x / partition A β) < ∞ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [gibbsLaw, integral_withDensity_eq_integral_toReal_smul₀ hm ht]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    change (ENNReal.ofReal (weight A β x / partition A β)).toReal * f x = _
    have hn : 0 ≤ weight A β x / partition A β :=
      div_nonneg (Real.exp_pos _).le hp.le
    rw [ENNReal.toReal_ofReal hn]
    simp only [smul_eq_mul, mul_comm])

end
end RecognitionPhysics.Derivation.Foundation.WilsonFiniteGibbsLaw
