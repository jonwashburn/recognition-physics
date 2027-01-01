import RecognitionPhysics.Derivation.Foundation.WilsonYorContourKernel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorContourEndpoint

open MeasureTheory
open Real
open Filter Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorContourKernel
open scoped Topology
noncomputable section

private theorem tendsto_real_sinh_atTop : Tendsto Real.sinh atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact self_le_sinh_iff.mpr hx

private theorem tendsto_real_sinh_atBot : Tendsto Real.sinh atBot atBot := by
  refine tendsto_atBot_mono' atBot ?_ tendsto_id
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  exact sinh_le_self_iff.mpr hx

private theorem tendsto_cauchy_argument_atTop (b : ℝ) :
    Tendsto (fun x : ℝ => sinh x / cosh b) atTop atTop := by
  exact tendsto_real_sinh_atTop.atTop_div_const (cosh_pos b)

private theorem tendsto_cauchy_argument_atBot (b : ℝ) :
    Tendsto (fun x : ℝ => sinh x / cosh b) atBot atBot := by
  exact tendsto_real_sinh_atBot.atBot_div_const (cosh_pos b)

private theorem tendsto_cauchy_arctan_atTop (b : ℝ) :
    Tendsto (fun x : ℝ => arctan (sinh x / cosh b)) atTop (𝓝 (π / 2)) := by
  exact (Real.tendsto_arctan_atTop.comp (tendsto_cauchy_argument_atTop b)).mono_right
    nhdsWithin_le_nhds

private theorem tendsto_cauchy_arctan_atBot (b : ℝ) :
    Tendsto (fun x : ℝ => arctan (sinh x / cosh b)) atBot (𝓝 (-(π / 2))) := by
  exact (Real.tendsto_arctan_atBot.comp (tendsto_cauchy_argument_atBot b)).mono_right
    nhdsWithin_le_nhds

private theorem continuous_cauchy_derivative (b : ℝ) :
    Continuous (fun x : ℝ => cosh x * cosh b / (cosh b ^ 2 + sinh x ^ 2)) := by
  have hden : ∀ x : ℝ, cosh b ^ 2 + sinh x ^ 2 ≠ 0 := by
    intro x
    positivity
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · exact hden

private theorem nonneg_cauchy_derivative (b x : ℝ) :
    0 ≤ cosh x * cosh b / (cosh b ^ 2 + sinh x ^ 2) := by
  positivity

theorem integral_cauchy_substitution_univ (b : ℝ) :
    (∫ x : ℝ, cosh x * cosh b / (cosh b ^ 2 + sinh x ^ 2)) = π := by
  let f : ℝ → ℝ := fun x => arctan (sinh x / cosh b)
  let g : ℝ → ℝ := fun x => cosh x * cosh b / (cosh b ^ 2 + sinh x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt f (g x) x := by
    intro x
    exact hasDerivAt_cauchy_substitution b x
  have hgcont : Continuous g := by
    exact continuous_cauchy_derivative b
  have htop : Tendsto f atTop (𝓝 (π / 2)) := by
    exact tendsto_cauchy_arctan_atTop b
  have hbot : Tendsto f atBot (𝓝 (-(π / 2))) := by
    exact tendsto_cauchy_arctan_atBot b
  have hIoi : IntegrableOn g (Ioi 0) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    · intro x hx
      exact hderiv x
    · intro x hx
      exact nonneg_cauchy_derivative b x
    · exact htop
  have hfi : ∀ R : ℝ, IntegrableOn g (Ioc (-R) 0) := by
    intro R
    exact (hgcont.intervalIntegrable (-R) 0).def'.mono_set Ioc_subset_uIoc
  have hnorm_limit :
      Tendsto (fun R : ℝ => ∫ x in (-R)..(0 : ℝ), ‖g x‖) atTop (𝓝 (π / 2)) := by
    have hsub : Tendsto (fun R : ℝ => f (-R)) atTop (𝓝 (-(π / 2))) :=
      hbot.comp tendsto_neg_atTop_atBot
    have hdiff : Tendsto (fun R : ℝ => f 0 - f (-R)) atTop
        (𝓝 (f 0 - (-(π / 2)))) := tendsto_const_nhds.sub hsub
    have hdiff' : Tendsto (fun R : ℝ => f 0 - f (-R)) atTop (𝓝 (π / 2)) := by
      simpa [f] using hdiff
    refine hdiff'.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hR0 : -R ≤ (0 : ℝ) := by linarith
    calc
      f 0 - f (-R) = ∫ x in (-R)..(0 : ℝ), g x := by
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ => hderiv x) (hgcont.intervalIntegrable (-R) 0)).symm
      _ = ∫ x in (-R)..(0 : ℝ), ‖g x‖ := by
        rw [intervalIntegral.integral_of_le hR0, intervalIntegral.integral_of_le hR0]
        refine setIntegral_congr_fun measurableSet_Ioc ?_
        intro x hx
        change g x = ‖g x‖
        rw [norm_eq_abs, abs_of_nonneg]
        exact nonneg_cauchy_derivative b x
  have hIic : IntegrableOn g (Iic 0) := by
    exact integrableOn_Iic_of_intervalIntegral_norm_tendsto (f := g)
      (a := fun R : ℝ => -R) (b := (0 : ℝ)) (I := π / 2) hfi
      tendsto_neg_atTop_atBot hnorm_limit
  have hgint : Integrable g := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hIic, hIoi⟩
  have hwhole := integral_of_hasDerivAt_of_tendsto hderiv hgint hbot htop
  dsimp [f, g] at hwhole ⊢
  convert hwhole using 1 <;> ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorContourEndpoint
