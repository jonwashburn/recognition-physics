import RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianQuotientBoundary

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianLeftVerticalEdge

open Complex Real Filter MeasureTheory Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorSimplePoles
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianResidues
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianBoundaryEnvelope
open RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianDenominatorBound
open scoped Interval Topology
noncomputable section

def gaussianLeftVerticalQuotient (x R y t : ℝ) : ℂ :=
  gaussianContourNumerator t ((-R : ℂ) + (y : ℂ) * I) /
    denominator x ((-R : ℂ) + (y : ℂ) * I)

private theorem denominator_left_eq_positive_reflection {x R y : ℝ} :
    denominator x ((-R : ℂ) + (y : ℂ) * I) =
      denominator x ((R : ℂ) + ((-y : ℂ) * I)) := by
  have hz : (-R : ℂ) + (y : ℂ) * I =
      -((R : ℂ) + ((-y : ℂ) * I)) := by
    push_cast
    ring
  rw [hz]
  unfold denominator
  rw [show (2 : ℂ) * -((R : ℂ) + ((-y : ℂ) * I)) =
      -(2 * ((R : ℂ) + ((-y : ℂ) * I))) by ring]
  rw [Complex.cosh_neg]

private theorem norm_denominator_left_lower {x R y : ℝ} (hR : 0 ≤ R) :
    Real.sinh (2 * R) - Real.cosh (2 * x) ≤
      ‖denominator x ((-R : ℂ) + (y : ℂ) * I)‖ := by
  rw [denominator_left_eq_positive_reflection]
  simpa only [ofReal_neg] using
    (norm_denominator_vertical_lower (x := x) (R := R) (y := -y) hR)

private theorem denominator_left_ne_zero {x R y : ℝ} (hR : 0 ≤ R)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R)) :
    denominator x ((-R : ℂ) + (y : ℂ) * I) ≠ 0 := by
  intro hz
  have h := norm_denominator_left_lower (x := x) (R := R) (y := y) hR
  rw [hz, norm_zero] at h
  linarith

private theorem norm_gaussianLeftVerticalQuotient_pointwise
    {x R v y t : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R))
    (hy0 : 0 ≤ y) (hyv : y ≤ v) :
    ‖gaussianLeftVerticalQuotient x R y t‖ ≤
      Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
        (Real.sinh (2 * R) - Real.cosh (2 * x)) := by
  have hyabs : |y| ≤ v := by simpa [abs_of_nonneg hy0] using hyv
  have hysq : y ^ 2 ≤ v ^ 2 := by
    nlinarith [sq_nonneg (v - y), sq_nonneg (v + y)]
  have hbase := norm_gaussianContourNumerator_vertical (R := -R) (y := y) ht
  have hden := norm_denominator_left_lower (x := x) (R := R) (y := y) hR
  have harg :
      2 * (|-R| + |y|) + (-(-R) ^ 2 + y ^ 2) / (2 * t) ≤
        2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t) := by
    rw [abs_neg, abs_of_nonneg hR]
    rw [show (-R) ^ 2 = R ^ 2 by ring]
    have hfrac : (-R ^ 2 + y ^ 2) / (2 * t) ≤
        (-R ^ 2 + v ^ 2) / (2 * t) := by
      exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * t)).2 (by linarith)
    linarith
  have hbase' : ‖gaussianContourNumerator t ((-R : ℂ) + (y : ℂ) * I)‖ ≤
      Real.exp (2 * (R + |y|) + (-R ^ 2 + y ^ 2) / (2 * t)) := by
    simpa [abs_of_nonneg hR, abs_neg, pow_two] using hbase
  rw [gaussianLeftVerticalQuotient, norm_div]
  have harg' :
      2 * (R + |y|) + (-R ^ 2 + y ^ 2) / (2 * t) ≤
        2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t) := by
    simpa [abs_neg, abs_of_nonneg hR, pow_two] using harg
  calc
    ‖gaussianContourNumerator t ((-↑R + ↑y * I))‖ /
        ‖denominator x (-↑R + ↑y * I)‖ ≤
        Real.exp (2 * (R + |y|) + (-R ^ 2 + y ^ 2) / (2 * t)) /
          (Real.sinh (2 * R) - Real.cosh (2 * x)) :=
      div_le_div₀ (by positivity) hbase' (sub_pos.mpr hgap) hden
    _ ≤ Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
          (Real.sinh (2 * R) - Real.cosh (2 * x)) :=
      div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg') (sub_pos.mpr hgap).le

theorem norm_gaussianLeftVerticalQuotient_intervalIntegral_le
    {x R v t : ℝ} (ht : 0 < t) (hR : 0 ≤ R) (hv : 0 ≤ v)
    (hgap : Real.cosh (2 * x) < Real.sinh (2 * R)) :
    ‖∫ y in 0..v, gaussianLeftVerticalQuotient x R y t‖ ≤
      v * Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
        (Real.sinh (2 * R) - Real.cosh (2 * x)) := by
  let c : ℝ := Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
    (Real.sinh (2 * R) - Real.cosh (2 * x))
  have hc : 0 ≤ c := by
    dsimp [c]
    exact div_nonneg (Real.exp_nonneg _) (sub_pos.mpr hgap).le
  have hcont : ContinuousOn (fun y : ℝ => gaussianLeftVerticalQuotient x R y t)
      (uIcc 0 v) := by
    change ContinuousOn
      (fun y : ℝ => gaussianContourNumerator t ((-R : ℂ) + (y : ℂ) * I) /
        denominator x ((-R : ℂ) + (y : ℂ) * I)) (uIcc 0 v)
    apply ContinuousOn.div₀
    · unfold gaussianContourNumerator
      fun_prop
    · unfold denominator
      fun_prop
    · intro y hy
      exact denominator_left_ne_zero hR hgap
  have hi : IntervalIntegrable (fun y : ℝ => gaussianLeftVerticalQuotient x R y t)
      volume 0 v := hcont.intervalIntegrable
  have hbound : ∀ᵐ y ∂volume.restrict (Ι 0 v),
      ‖gaussianLeftVerticalQuotient x R y t‖ ≤ c := by
    filter_upwards [self_mem_ae_restrict measurableSet_uIoc] with y hy
    have hy' : y ∈ Ioc 0 v := by simpa [uIoc_of_le hv] using hy
    exact norm_gaussianLeftVerticalQuotient_pointwise ht hR hv hgap
      (le_of_lt hy'.1) hy'.2
  have hci : IntervalIntegrable (fun _ : ℝ => c) volume 0 v := intervalIntegrable_const
  have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le hbound hci
  calc
    ‖∫ y in 0..v, gaussianLeftVerticalQuotient x R y t‖ ≤
        ‖∫ _y in 0..v, c‖ := hnorm
    _ = v * c := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul, abs_of_nonneg hv, abs_of_nonneg hc]
    _ = v * Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) /
        (Real.sinh (2 * R) - Real.cosh (2 * x)) := by
      simp [c]
      ring

private theorem tendsto_left_exponent_atBot {v t : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ => 2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) atTop atBot := by
  have hsquare : Tendsto (fun R : ℝ => R ^ 2) atTop atTop := by
    simpa [pow_two] using (tendsto_mul_self_atTop : Tendsto (fun R : ℝ => R * R) atTop atTop)
  have hquad : Tendsto (fun R : ℝ => (-R ^ 2) / (2 * t)) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp hsquare).atBot_div_const (by positivity : 0 < 2 * t)
  refine tendsto_atBot.2 fun b => ?_
  let C : ℝ := 2 * v + v ^ 2 / (2 * t)
  let M : ℝ := max (max 0 (8 * t)) ((C - b) / 2)
  filter_upwards [eventually_ge_atTop M] with R hR
  have hRA : max 0 (8 * t) ≤ R := le_trans (le_max_left _ _) hR
  have hR0 : 0 ≤ R := le_trans (le_max_left _ _) hRA
  have hR8 : 8 * t ≤ R := le_trans (le_max_right _ _) hRA
  have hsquare' : 8 * t * R ≤ R ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hR8 hR0
    simpa [pow_two, mul_assoc] using hmul
  have hquad' : -R ^ 2 / (2 * t) ≤ -4 * R := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * t)).2
    nlinarith [hsquare']
  have hRC : (C - b) / 2 ≤ R := le_trans (le_max_right _ _) hR
  dsimp [C] at hRC ⊢
  have hsplit : (-R ^ 2 + v ^ 2) / (2 * t) =
      -R ^ 2 / (2 * t) + v ^ 2 / (2 * t) := by ring
  rw [hsplit]
  nlinarith [hquad', hRC]

theorem tendsto_gaussianLeftVerticalQuotient_intervalIntegral_nhds_zero
    {x v t : ℝ} (ht : 0 < t) (hv : 0 ≤ v) :
    Tendsto (fun R : ℝ => ∫ y in 0..v, gaussianLeftVerticalQuotient x R y t)
      atTop (𝓝 0) := by
  have hExp : Tendsto (fun R : ℝ =>
      Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_left_exponent_atBot ht hv)
  have hExpV : Tendsto (fun R : ℝ => v * Real.exp
      (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hExp : Tendsto (fun R : ℝ => v * Real.exp
      (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t))) atTop (𝓝 (v * 0)))
  have hSinh : Tendsto (fun R : ℝ => Real.sinh (2 * R)) atTop atTop := by
    have htwo : Tendsto (fun R : ℝ => 2 * R) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (r := (2 : ℝ)) (f := fun R : ℝ => R)
        (l := atTop) (by norm_num)).mpr tendsto_id
    have hsinh : Tendsto Real.sinh atTop atTop := by
      refine tendsto_atTop_mono' atTop (f₁ := fun R : ℝ => R)
        (f₂ := Real.sinh) ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact Real.self_le_sinh_iff.mpr hR
    exact hsinh.comp htwo
  have hgap : ∀ᶠ R : ℝ in atTop, Real.cosh (2 * x) < Real.sinh (2 * R) := by
    filter_upwards [hSinh.eventually (eventually_gt_atTop (Real.cosh (2 * x)))] with R hR
    exact hR
  have hnorm : Tendsto (fun R : ℝ =>
      ‖∫ y in 0..v, gaussianLeftVerticalQuotient x R y t‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f := fun R : ℝ => ‖∫ y in 0..v, gaussianLeftVerticalQuotient x R y t‖)
      (g := fun _ : ℝ => 0) (h := fun R : ℝ =>
        v * Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)))
      tendsto_const_nhds hExpV ?_ ?_
    · filter_upwards [hgap] with R hR
      exact norm_nonneg _
    · filter_upwards [hgap, eventually_ge_atTop (0 : ℝ),
        hSinh.eventually (eventually_ge_atTop (1 + Real.cosh (2 * x)))] with R hR hR0 hlarge
      have hbound := norm_gaussianLeftVerticalQuotient_intervalIntegral_le ht hR0 hv hR
      have hden : 1 ≤ Real.sinh (2 * R) - Real.cosh (2 * x) := by linarith
      have hdenpos : 0 < Real.sinh (2 * R) - Real.cosh (2 * x) := lt_of_lt_of_le zero_lt_one hden
      exact le_trans hbound ((div_le_iff₀ hdenpos).2 (by
        have hA : 0 ≤ v * Real.exp (2 * (R + v) + (-R ^ 2 + v ^ 2) / (2 * t)) := by positivity
        nlinarith [mul_nonneg hA (sub_nonneg.mpr hden)]))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorGaussianLeftVerticalEdge
