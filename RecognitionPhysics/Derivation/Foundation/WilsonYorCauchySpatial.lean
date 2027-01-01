import RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace RecognitionPhysics.Derivation.Foundation.WilsonYorCauchySpatial

open MeasureTheory
open Real
open Filter Set
open RecognitionPhysics.Derivation.Foundation.WilsonYorCauchyIntegral
open scoped Topology
noncomputable section

private def spatialIntegrand (b r x : ℝ) : ℝ :=
  cosh x * cos (r * sinh x) / (cosh b ^ 2 + sinh x ^ 2)

private theorem spatial_integrableOn_Ioi {b r : ℝ} :
    IntegrableOn (spatialIntegrand b r) (Ioi (0 : ℝ)) := by
  let q : ℝ → ℝ := fun x => cosh x * cosh b /
    (cosh b ^ 2 + sinh x ^ 2)
  have hqderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => arctan (sinh y / cosh b)) (q x) x := by
    intro x
    have hbase := (hasDerivAt_arctan (x := sinh x / cosh b)).comp x
      ((hasDerivAt_sinh x).div_const (cosh b))
    have hden : cosh b ≠ 0 := ne_of_gt (cosh_pos b)
    dsimp [q]
    convert hbase using 1
    field_simp [hden]
  have hqnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ q x := by
    intro x hx
    dsimp [q]
    positivity
  have hqtop : Tendsto (fun x : ℝ => arctan (sinh x / cosh b))
      atTop (𝓝 (π / 2)) := by
    have hsinh : Tendsto Real.sinh atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_id
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact self_le_sinh_iff.mpr hx
    exact (Real.tendsto_arctan_atTop.comp
      (hsinh.atTop_div_const (cosh_pos b))).mono_right nhdsWithin_le_nhds
  have hqint : IntegrableOn q (Ioi (0 : ℝ)) := by
    apply integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
    · intro x hx
      exact hqderiv x
    · exact hqnonneg
    · exact hqtop
  have hbound : ∀ x ∈ Ioi (0 : ℝ),
      ‖spatialIntegrand b r x‖ ≤ q x := by
    intro x hx
    dsimp [spatialIntegrand, q]
    rw [abs_div, abs_mul]
    have hcosh : 0 ≤ cosh x := le_of_lt (cosh_pos x)
    have hb0 : 0 ≤ cosh b := le_of_lt (cosh_pos b)
    have hden : 0 ≤ cosh b ^ 2 + sinh x ^ 2 := by positivity
    rw [abs_of_nonneg hcosh, abs_of_nonneg hden]
    gcongr
    exact (abs_cos_le_one _).trans (one_le_cosh b)
  refine Integrable.mono' hqint ?_ ?_
  · exact (ContinuousOn.aestronglyMeasurable (by
      apply ContinuousOn.div₀
      · fun_prop
      · fun_prop
      · intro x hx
        positivity) measurableSet_Ioi)
  · exact ae_restrict_of_forall_mem measurableSet_Ioi hbound

private theorem cauchy_spatial_integrable {b : ℝ} (hb : 0 < cosh b) (r : ℝ) :
    Integrable (fun y : ℝ => cos (r * y) *
      (2 * cosh b / (cosh b ^ 2 + y ^ 2))) := by
  have hbase : Integrable (fun z : ℝ => (1 + z ^ 2)⁻¹) :=
    integrable_inv_one_add_sq
  have hscaled : Integrable (fun y : ℝ =>
      (1 + ((1 / cosh b) * y) ^ 2)⁻¹) := by
    have hc : (1 / cosh b : ℝ) ≠ 0 := by positivity
    simpa [mul_comm] using hbase.comp_mul_left' hc
  have hmul : Integrable (fun y : ℝ =>
      (2 * cosh b) / cosh b ^ 2 *
        (1 + ((1 / cosh b) * y) ^ 2)⁻¹) :=
    hscaled.const_mul ((2 * cosh b) / cosh b ^ 2)
  have hrat : Integrable (fun y : ℝ =>
      2 * cosh b / (cosh b ^ 2 + y ^ 2)) := by
    apply hmul.congr
    filter_upwards [] with y
    have hden : 0 < cosh b ^ 2 + y ^ 2 := by positivity
    field_simp [hb.ne', hden.ne']
  refine Integrable.mono hrat ?_ ?_
  · fun_prop
  · filter_upwards [] with y
    dsimp
    rw [abs_mul]
    have hrat0 : 0 ≤ 2 * cosh b / (cosh b ^ 2 + y ^ 2) := by positivity
    rw [abs_of_nonneg hrat0]
    calc
      |cos (r * y)| * (2 * cosh b / (cosh b ^ 2 + y ^ 2)) ≤
          1 * (2 * cosh b / (cosh b ^ 2 + y ^ 2)) :=
        mul_le_mul_of_nonneg_right (abs_cos_le_one _) hrat0
      _ = 2 * cosh b / (cosh b ^ 2 + y ^ 2) := one_mul _

theorem cauchy_spatial_integral {b r : ℝ} (hr : 0 ≤ r) :
    (∫ x : ℝ, spatialIntegrand b r x) =
      Real.pi / cosh b * Real.exp (-r * cosh b) := by
  have hb : 0 < cosh b := cosh_pos b
  let f : ℝ → ℝ := fun x => sinh x
  let g : ℝ → ℝ := fun y => cos (r * y) *
    (2 * cosh b / (cosh b ^ 2 + y ^ 2))
  have hf : ContinuousOn f (Ici (0 : ℝ)) := by
    exact (continuous_sinh.continuousOn)
  have hft : Tendsto f atTop atTop := by
    dsimp [f]
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact self_le_sinh_iff.mpr hx
  have hff' : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivWithinAt f (cosh x) (Ioi x) x := by
    intro x hx
    exact (hasDerivAt_sinh x).hasDerivWithinAt
  have hgcont : ContinuousOn g (f '' Ioi (0 : ℝ)) := by
    apply Continuous.continuousOn
    dsimp [g]
    exact (by
      apply Continuous.mul
      · fun_prop
      · apply Continuous.div₀
        · fun_prop
        · fun_prop
        · intro y
          positivity)
  have hglocal : Integrable g := by
    dsimp [g]
    exact cauchy_spatial_integrable hb r
  have hg1 : IntegrableOn g (f '' Ici (0 : ℝ)) :=
    hglocal.integrableOn.mono_set (subset_univ _)
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * cosh x)
      (Ici (0 : ℝ)) := by
    have hsp := spatial_integrableOn_Ioi (b := b) (r := r)
    have hsp' : IntegrableOn (spatialIntegrand b r) (Ici (0 : ℝ)) :=
      Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hsp
    have hm := hsp'.const_mul (2 * cosh b)
    apply hm.congr
    filter_upwards [] with x
    dsimp [g, f, spatialIntegrand]
    field_simp [hb.ne']
  have hsub := integral_comp_mul_deriv_Ioi (f := f) (f' := fun x => cosh x)
    (g := g) (a := (0 : ℝ)) hf hft hff' hgcont hg1 hg2
  have hwhole : (∫ y : ℝ, g y) =
      2 * Real.pi * Real.exp (-r * cosh b) := by
    simpa [g, mul_comm, abs_of_nonneg hr] using
      (cauchyCosine_integral (a := cosh b) hb r)
  have hpos : (∫ y in Ioi (0 : ℝ), g y) =
      Real.pi * Real.exp (-r * cosh b) := by
    have heven : (∫ y : ℝ, g y) =
        2 * (∫ y in Ioi (0 : ℝ), g y) := by
      rw [← integral_comp_abs (f := g)]
      apply integral_congr_ae
      filter_upwards [] with y
      by_cases hy : 0 ≤ y
      · rw [abs_of_nonneg hy]
      · have hy' : y < 0 := lt_of_not_ge hy
        rw [abs_of_neg hy']
        dsimp [g]
        simp [g, Real.cos_neg, neg_mul]
    linarith [hwhole, heven]
  have hsp_pos : (∫ x in Ioi (0 : ℝ),
      spatialIntegrand b r x) =
        Real.pi / (2 * cosh b) * Real.exp (-r * cosh b) := by
    have hsub' : (∫ x in Ioi (0 : ℝ),
        2 * cosh b * spatialIntegrand b r x) =
        Real.pi * Real.exp (-r * cosh b) := by
      calc
        (∫ x in Ioi (0 : ℝ), 2 * cosh b * spatialIntegrand b r x) =
            ∫ x in Ioi (0 : ℝ), (g ∘ f) x * cosh x := by
          apply integral_congr_ae
          filter_upwards [] with x
          dsimp [g, f, spatialIntegrand]
          field_simp [hb.ne']
        _ = ∫ y in Ioi (f 0), g y := hsub
        _ = ∫ y in Ioi (0 : ℝ), g y := by simp [f]
        _ = Real.pi * Real.exp (-r * cosh b) := hpos
    have hconst := integral_const_mul (μ := volume.restrict (Ioi (0 : ℝ)))
      (2 * cosh b) (spatialIntegrand b r)
    rw [hconst] at hsub'
    have hc : (2 * cosh b : ℝ) ≠ 0 := by positivity
    have hratio : (∫ x in Ioi (0 : ℝ), spatialIntegrand b r x) =
        (Real.pi * Real.exp (-r * cosh b)) / (2 * cosh b) := by
      apply (eq_div_iff hc).2
      simpa [mul_comm, mul_left_comm, mul_assoc] using hsub'
    convert hratio using 1 <;> ring
  have habs := integral_comp_abs (f := spatialIntegrand b r)
  have hpoint : ∀ x : ℝ, spatialIntegrand b r |x| =
      spatialIntegrand b r x := by
    intro x
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [abs_of_neg hx']
      dsimp [spatialIntegrand]
      simp [Real.cosh_neg, Real.sinh_neg, Real.cos_neg, neg_mul]
  calc
    (∫ x : ℝ, spatialIntegrand b r x) =
        ∫ x : ℝ, spatialIntegrand b r |x| := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (hpoint x).symm
    _ = 2 * (∫ x in Ioi (0 : ℝ), spatialIntegrand b r x) := habs
    _ = Real.pi / cosh b * Real.exp (-r * cosh b) := by
      rw [hsp_pos]
      ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonYorCauchySpatial
