import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianQuotientBoundary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Ring

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianVerticalEdgeLimit

open Complex Real
open Filter MeasureTheory Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianQuotientBoundary
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open scoped Interval Topology
noncomputable section

def gaussianVerticalQuotient (x R y t : ℝ) : ℂ :=
  gaussianContourNumerator t ((R : ℂ) + (y : ℂ) * I) /
    denominator x ((R : ℂ) + (y : ℂ) * I)

private theorem norm_gaussianVerticalQuotient_on_Icc_le
    {x R v y t : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (_hv : 0 ≤ v)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R))
    (hy : -v ≤ y) (hy' : y ≤ v) :
    ‖gaussianVerticalQuotient x R y t‖ ≤
      Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
        (Real.sinh (2 * R) - Real.cosh (2 * x)) := by
  have hyabs : |y| ≤ v := (abs_le).2 ⟨by linarith, by linarith⟩
  have hysq : y ^ 2 ≤ v ^ 2 := by
    nlinarith [sq_nonneg (v - y), sq_nonneg (v + y)]
  have hden : 0 < Real.sinh (2 * R) - Real.cosh (2 * x) := sub_pos.mpr hgap
  have harg :
      2 * (|R| + |y|) + (-R ^ 2 + y ^ 2) / (2 * t) ≤
        2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t) := by
    rw [abs_of_nonneg hR]
    have hfrac : (-R ^ 2 + y ^ 2) / (2 * t) ≤
        (-R ^ 2 + v ^ 2) / (2 * t) := by
      exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * t)).2 (by linarith)
    linarith
  have hbase := norm_gaussianContourQuotient_vertical_le
    (x := x) (R := R) (y := y) (t := t) ht hR hgap
  rw [show gaussianVerticalQuotient x R y t =
      gaussianContourNumerator t ((R : ℂ) + (y : ℂ) * I) /
        denominator x ((R : ℂ) + (y : ℂ) * I) by rfl]
  calc
    ‖gaussianContourNumerator t ((R : ℂ) + (y : ℂ) * I) /
        denominator x ((R : ℂ) + (y : ℂ) * I)‖ ≤
        Real.exp (2 * (|R| + |y|) + (-R ^ 2 + y ^ 2) / (2 * t)) /
          (Real.sinh (2 * R) - Real.cosh (2 * x)) := hbase
    _ ≤ Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
          (Real.sinh (2 * R) - Real.cosh (2 * x)) := by
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) hden.le

theorem norm_gaussianVerticalQuotient_intervalIntegral_le
    {x R v t : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R)) :
    ‖∫ y in (-v)..v, gaussianVerticalQuotient x R y t‖ ≤
      (2 * v) * Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
        (Real.sinh (2 * R) - Real.cosh (2 * x)) := by
  let c : ℝ := Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
    (Real.sinh (2 * R) - Real.cosh (2 * x))
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (Real.exp_nonneg _) (sub_pos.mpr hgap).le
  have hcont : ContinuousOn (fun y : ℝ => gaussianVerticalQuotient x R y t)
      (uIcc (-v) v) := by
    change ContinuousOn
      (fun y : ℝ => gaussianContourNumerator t ((R : ℂ) + (y : ℂ) * I) /
        denominator x ((R : ℂ) + (y : ℂ) * I)) (uIcc (-v) v)
    apply ContinuousOn.div₀
    · unfold gaussianContourNumerator
      fun_prop
    · unfold denominator
      fun_prop
    · intro y hy
      exact denominator_vertical_ne_zero hR hgap
  have hi : IntervalIntegrable (fun y : ℝ => gaussianVerticalQuotient x R y t)
      volume (-v) v := hcont.intervalIntegrable
  have hbound : ∀ᵐ y ∂volume.restrict (Ι (-v) v),
      ‖gaussianVerticalQuotient x R y t‖ ≤ c := by
    filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with y hy
    have hy' : y ∈ Ioc (-v) v := by
      simpa [uIoc_of_le (by linarith : -v ≤ v)] using hy
    have hy'' : -v ≤ y := le_of_lt hy'.1
    have hy''' : y ≤ v := hy'.2
    exact norm_gaussianVerticalQuotient_on_Icc_le ht hR hv hgap hy'' hy'''
  have hci : IntervalIntegrable (fun _ : ℝ => c) volume (-v) v :=
    intervalIntegrable_const
  have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le hbound hci
  rw [intervalIntegral.integral_const] at hnorm
  simp only [smul_eq_mul, abs_of_nonneg hc] at hnorm
  have hdiff : v - -v = 2 * v := by ring
  rw [hdiff, abs_of_nonneg (mul_nonneg (by positivity) hc)] at hnorm
  calc
    ‖∫ y in (-v)..v, gaussianVerticalQuotient x R y t‖ ≤ 2 * v * c := by
      simpa using hnorm
    _ = (2 * v) * Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
        (Real.sinh (2 * R) - Real.cosh (2 * x)) := by
      dsimp [c]
      ring

private theorem tendsto_real_sinh_two_atTop :
    Tendsto (fun R : ℝ => Real.sinh (2 * R)) atTop atTop := by
  have htwo : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (r := (2 : ℝ)) (f := fun R : ℝ => R)
      (l := atTop) (by norm_num)).mpr tendsto_id
  have hsinh : Tendsto Real.sinh atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun R : ℝ => R)
      (f₂ := Real.sinh) ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact Real.self_le_sinh_iff.mpr hR
  exact hsinh.comp htwo

private theorem tendsto_neg_sq_atTop :
    Tendsto (fun R : ℝ => -R ^ 2) atTop atBot := by
  have hsquare : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
    simpa [pow_two] using (tendsto_mul_self_atTop : Tendsto (fun R : ℝ => R * R) atTop atTop)
  exact tendsto_neg_atTop_atBot.comp hsquare

private theorem tendsto_vertical_gaussian_exponent_atBot
    {v t : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ => 2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) atTop atBot := by
  have hquad : Tendsto (fun R : ℝ => (-R ^ 2) / (2 * t)) atTop atBot := by
    exact tendsto_neg_sq_atTop.atBot_div_const (by positivity : 0 < (2 * t))
  have hlin : Tendsto (fun R : ℝ => 2 * (R + v)) atTop atTop := by
    refine tendsto_atTop_mono' atTop (f₁ := fun R : ℝ => R)
      (f₂ := fun R : ℝ => 2 * (R + v)) ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (max 0 (-2 * v))] with R hR
    have hR' : -2 * v ≤ R := le_trans (le_max_right _ _) hR
    linarith

  refine tendsto_atBot.2 fun b => ?_
  let C : ℝ := 2 * v + v ^ 2 / (2 * t)
  let M : ℝ := max (max 0 (8 * t)) ((C - b) / 2)
  filter_upwards [eventually_ge_atTop M] with R hR
  have hRA : max 0 (8 * t) ≤ R := le_trans (le_max_left _ _) hR
  have hR0 : 0 ≤ R := le_trans (le_max_left _ _) hRA
  have hR8 : 8 * t ≤ R := le_trans (le_max_right _ _) hRA
  have hsquare : 8 * t * R ≤ R ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hR8 hR0
    simpa [pow_two, mul_assoc] using hmul
  have hquad' : -R ^ 2 / (2 * t) ≤ -4 * R := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).2
    nlinarith [hsquare]
  have hRC : (C - b) / 2 ≤ R := le_trans (le_max_right _ _) hR
  dsimp [C] at hRC ⊢
  have hsplit : (-R ^ 2 + v ^ 2) / (2 * t) =
      -R ^ 2 / (2 * t) + v ^ 2 / (2 * t) := by ring
  rw [hsplit]
  nlinarith [hquad', hRC]

theorem tendsto_gaussianVerticalQuotient_intervalIntegral_nhds_zero
    {x v t : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ =>
      ∫ y in (-v)..v, gaussianVerticalQuotient x R y t) atTop (𝓝 0) := by
  have hExp : Tendsto (fun R : ℝ =>
      Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t))) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp (tendsto_vertical_gaussian_exponent_atBot ht hv)
  have hExpV : Tendsto (fun R : ℝ =>
      (2 * v) * Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hExp :
      Tendsto (fun R : ℝ => (2 * v) *
        Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t))) atTop (𝓝 ((2 * v) * 0)))
  have hSinh : Tendsto (fun R : ℝ => Real.sinh (2 * R)) atTop atTop :=
    tendsto_real_sinh_two_atTop
  have hgap : ∀ᶠ R : ℝ in atTop, Real.cosh (2 * x) < Real.sinh (2 * R) := by
    filter_upwards [hSinh.eventually (eventually_gt_atTop (Real.cosh (2 * x)))] with R hR
    exact hR
  have hnorm : Tendsto (fun R : ℝ =>
      ‖∫ y in (-v)..v, gaussianVerticalQuotient x R y t‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun R : ℝ => ‖∫ y in (-v)..v, gaussianVerticalQuotient x R y t‖)
      (g := fun _ : ℝ => 0) (h := fun R : ℝ =>
        (2 * v) * Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)))
      (tendsto_const_nhds) hExpV ?_ ?_
    · filter_upwards [hgap] with R hR
      exact norm_nonneg _
    · filter_upwards [hgap, eventually_ge_atTop (0 : ℝ),
        hSinh.eventually (eventually_ge_atTop (1 + Real.cosh (2 * x)))] with R hR hR0 hlarge
      have hbound := norm_gaussianVerticalQuotient_intervalIntegral_le ht hR0 hv hR
      exact le_trans hbound (by
        have hden : 1 ≤ Real.sinh (2 * R) - Real.cosh (2 * x) := by
          linarith
        have hdenpos : 0 < Real.sinh (2 * R) - Real.cosh (2 * x) :=
          lt_of_lt_of_le zero_lt_one hden
        exact (div_le_iff₀ hdenpos).2 (by
          have hA : 0 ≤ (2 * v) *
              Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) := by positivity
          nlinarith [mul_nonneg hA (sub_nonneg.mpr hden)]))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianVerticalEdgeLimit
