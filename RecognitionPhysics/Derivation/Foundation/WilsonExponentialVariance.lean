import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Moments.Variance

namespace RecognitionPhysics.Derivation.Foundation.WilsonExponentialVariance

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

private theorem exp_half_sq_lipschitz_ordered {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
    (Real.exp (-x / 2) - Real.exp (-y / 2)) ^ 2 ≤
      (1 / 4 : ℝ) * (x - y) ^ 2 := by
  have hδ : 0 ≤ (y - x) / 2 := by linarith
  have hlin : 1 - Real.exp (-((y - x) / 2)) ≤ (y - x) / 2 := by
    have h := Real.one_sub_le_exp_neg ((y - x) / 2)
    linarith
  have hexp0 : 0 ≤ Real.exp (-x / 2) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-x / 2) ≤ 1 := by
    apply (Real.exp_le_one_iff).2
    linarith
  have hnon : 0 ≤ 1 - Real.exp (-((y - x) / 2)) := by
    apply sub_nonneg.mpr
    apply (Real.exp_le_one_iff).2
    linarith
  have hmul := mul_le_mul_of_nonneg_right hexp1 hnon
  have hdir : Real.exp (-x / 2) - Real.exp (-y / 2) ≤ (y - x) / 2 := by
    have heq : Real.exp (-y / 2) =
        Real.exp (-x / 2) * Real.exp (-((y - x) / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    calc
      Real.exp (-x / 2) -
            Real.exp (-x / 2) * Real.exp (-((y - x) / 2)) =
          Real.exp (-x / 2) *
            (1 - Real.exp (-((y - x) / 2))) := by ring
      _ ≤ 1 * (1 - Real.exp (-((y - x) / 2))) := hmul
      _ ≤ (y - x) / 2 := by simpa using hlin
  have hnon' : 0 ≤ Real.exp (-x / 2) - Real.exp (-y / 2) := by
    apply sub_nonneg.mpr
    apply Real.exp_le_exp.mpr
    linarith
  nlinarith [sq_nonneg ((y - x) / 2)]

theorem exp_half_sq_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Real.exp (-x / 2) - Real.exp (-y / 2)) ^ 2 ≤
      (1 / 4 : ℝ) * (x - y) ^ 2 := by
  rcases le_total x y with hxy | hyx
  · exact exp_half_sq_lipschitz_ordered hx hy hxy
  · have h := exp_half_sq_lipschitz_ordered hy hx hyx
    nlinarith [h]

theorem fourth_remainder_le_sq {x m : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) :
    x ^ 4 - m ^ 4 - 4 * m ^ 3 * (x - m) ≤ 6 * (x - m) ^ 2 := by
  have hx2 : x ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
  have hm2 : m ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hm1)]
  have hxm : x * m ≤ 1 := by
    simpa only [one_mul] using (mul_le_mul hx1 hm1 hm0 (by positivity))
  have hcoef : x ^ 2 + 2 * x * m + 3 * m ^ 2 ≤ 6 := by
    nlinarith
  have hfactor : x ^ 4 - m ^ 4 - 4 * m ^ 3 * (x - m) =
      (x - m) ^ 2 * (x ^ 2 + 2 * x * m + 3 * m ^ 2) := by
    ring
  rw [hfactor]
  exact (mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)).trans_eq (by ring)

private theorem exp_half_bounds {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x / 2) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, ?_⟩
  apply (Real.exp_le_one_iff).2
  linarith

theorem exp_half_variance_supplier
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : Ω → ℝ)
    (ht : AEMeasurable t μ)
    (hbound : ∀ᵐ x ∂μ, t x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :
    4 * Var[fun x => Real.exp (-t x / 2); μ] ≤ Var[t; μ] := by
  let X : Ω → ℝ := fun x => Real.exp (-t x / 2)
  have htLp : MemLp t 2 μ := memLp_of_bounded hbound ht.aestronglyMeasurable 2
  have htint : Integrable t μ := htLp.integrable one_le_two
  have htX : Measurable (fun y : ℝ => Real.exp (-y / 2)) := by fun_prop
  have hXae : AEMeasurable X μ := by
    exact htX.aemeasurable.comp_aemeasurable ht
  have hXbound : ∀ᵐ x ∂μ, X x ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hbound] with x hx
    exact exp_half_bounds hx.1
  have hXLp : MemLp X 2 μ :=
    memLp_of_bounded hXbound hXae.aestronglyMeasurable 2
  let mt : ℝ := ∫ x, t x ∂μ
  have hmt0 : 0 ≤ mt := by
    apply integral_nonneg_of_ae
    filter_upwards [hbound] with x hx
    exact hx.1
  have hmt1 : mt ≤ (1 / 2 : ℝ) := by
    have hle := integral_mono_ae htint (integrable_const (1 / 2 : ℝ))
      (hbound.mono fun x hx => hx.2)
    simpa [mt, integral_const, probReal_univ] using hle
  let mX : ℝ := ∫ x, X x ∂μ
  have hpoint : ∀ᵐ x ∂μ,
      (X x - Real.exp (-mt / 2)) ^ 2 ≤
        (1 / 4 : ℝ) * (t x - mt) ^ 2 := by
    filter_upwards [hbound] with x hx
    exact exp_half_sq_lipschitz hx.1 hmt0
  have hcenterX : Integrable (fun x => (X x - Real.exp (-mt / 2)) ^ 2) μ := by
    exact (hXLp.sub (memLp_const _)).integrable_sq
  have hcenterT : Integrable (fun x => (t x - mt) ^ 2) μ := by
    exact (htLp.sub (memLp_const _)).integrable_sq
  have hcenter :
      (∫ x, (X x - Real.exp (-mt / 2)) ^ 2 ∂μ) ≤
        (1 / 4 : ℝ) * ∫ x, (t x - mt) ^ 2 ∂μ := by
    calc
      (∫ x, (X x - Real.exp (-mt / 2)) ^ 2 ∂μ) ≤
          ∫ x, (1 / 4 : ℝ) * (t x - mt) ^ 2 ∂μ :=
        integral_mono_ae hcenterX
          (hcenterT.const_mul (1 / 4 : ℝ)) hpoint
      _ = (1 / 4 : ℝ) * ∫ x, (t x - mt) ^ 2 ∂μ := by
        rw [integral_const_mul]
  have hvarX : Var[X; μ] ≤
      (∫ x, (X x - Real.exp (-mt / 2)) ^ 2 ∂μ) := by
    calc
      Var[X; μ] = Var[fun x => X x - Real.exp (-mt / 2); μ] := by
        symm
        simpa [sub_eq_add_neg] using
          (variance_add_const hXae.aestronglyMeasurable (-Real.exp (-mt / 2)))
      _ ≤ ∫ x, (X x - Real.exp (-mt / 2)) ^ 2 ∂μ :=
        variance_le_expectation_sq (hXae.sub_const _).aestronglyMeasurable
  have hvarT : Var[t; μ] = ∫ x, (t x - mt) ^ 2 ∂μ := by
    simpa [mt] using (variance_eq_integral ht)
  have hcompare : Var[X; μ] ≤ (1 / 4 : ℝ) * Var[t; μ] := by
    calc
      Var[X; μ] ≤ ∫ x, (X x - Real.exp (-mt / 2)) ^ 2 ∂μ := hvarX
      _ ≤ (1 / 4 : ℝ) * ∫ x, (t x - mt) ^ 2 ∂μ := hcenter
      _ = (1 / 4 : ℝ) * Var[t; μ] := by rw [hvarT]
  dsimp [X] at hcompare
  nlinarith

theorem fourth_moment_defect_le_six_variance
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ)
    (hX : AEMeasurable X μ)
    (hbound : ∀ᵐ x ∂μ, X x ∈ Set.Icc (0 : ℝ) 1) :
    (∫ x, X x ^ 4 ∂μ) - (∫ x, X x ∂μ) ^ 4 ≤ 6 * Var[X; μ] := by
  have hXLp2 : MemLp X 2 μ :=
    memLp_of_bounded hbound hX.aestronglyMeasurable 2
  have hfour : Integrable (fun x => X x ^ 4) μ := by
    apply hXLp2.integrable_sq.mono'
      (hX.aestronglyMeasurable.pow 4)
    filter_upwards [hbound] with x hx
    have hx2 : X x ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    change |X x ^ 4| ≤ X x ^ 2
    rw [abs_pow, abs_of_nonneg hx.1]
    nlinarith [mul_nonneg (sq_nonneg (X x)) (sub_nonneg.mpr hx2)]
  let m : ℝ := ∫ x, X x ∂μ
  have hpoint : ∀ᵐ x ∂μ,
      X x ^ 4 - m ^ 4 - 4 * m ^ 3 * (X x - m) ≤
        6 * (X x - m) ^ 2 := by
    have hm0 : 0 ≤ m := by
      apply integral_nonneg_of_ae
      filter_upwards [hbound] with x hx
      exact hx.1
    have hm1 : m ≤ 1 := by
      have hle := integral_mono_ae (hXLp2.integrable one_le_two)
        (integrable_const (1 : ℝ))
        (hbound.mono fun x hx => hx.2)
      simpa [m, integral_const, probReal_univ] using hle
    filter_upwards [hbound] with x hx
    exact fourth_remainder_le_sq hx.1 hx.2 hm0 hm1
  have hcenter : Integrable (fun x => (X x - m) ^ 2) μ :=
    (hXLp2.sub (memLp_const _)).integrable_sq
  have hcenter1 : Integrable (fun x => X x - m) μ :=
    (hXLp2.sub (memLp_const _)).integrable one_le_two
  have hlin : Integrable (fun x => 4 * m ^ 3 * (X x - m)) μ :=
    hcenter1.const_mul _
  have hleft : Integrable
      (fun x => X x ^ 4 - m ^ 4 - 4 * m ^ 3 * (X x - m)) μ :=
    (hfour.sub (integrable_const _)).sub hlin
  have hright : Integrable (fun x => 6 * (X x - m) ^ 2) μ :=
    hcenter.const_mul _
  have hi := integral_mono_ae hleft hright hpoint
  have hleft_eq :
      (∫ x, X x ^ 4 - m ^ 4 - 4 * m ^ 3 * (X x - m) ∂μ) =
        (∫ x, X x ^ 4 ∂μ) - m ^ 4 := by
    have hsub : (∫ x, X x - m ∂μ) =
        (∫ x, X x ∂μ) - ∫ x, (fun _ : Ω => m) x ∂μ := by
      simpa only [Pi.sub_apply] using
        (integral_sub (f := X) (g := fun _ : Ω => m)
          (hXLp2.integrable one_le_two) (integrable_const _))
    have houter :
        (∫ x, (X x ^ 4 - m ^ 4) - 4 * m ^ 3 * (X x - m) ∂μ) =
          (∫ x, X x ^ 4 - m ^ 4 ∂μ) -
            ∫ x, 4 * m ^ 3 * (X x - m) ∂μ := by
      simpa only [Pi.sub_apply] using
        (integral_sub
          (f := fun x => X x ^ 4 - m ^ 4)
          (g := fun x => 4 * m ^ 3 * (X x - m))
          (hfour.sub (integrable_const _)) hlin)
    have hinner :
        (∫ x, X x ^ 4 - m ^ 4 ∂μ) =
          (∫ x, X x ^ 4 ∂μ) - ∫ x, (fun _ : Ω => m ^ 4) x ∂μ := by
      simpa only [Pi.sub_apply] using
        (integral_sub (f := fun x => X x ^ 4)
          (g := fun _ : Ω => m ^ 4) hfour (integrable_const _))
    rw [houter, hinner, integral_const, integral_const_mul, hsub,
      integral_const]
    simp only [probReal_univ, one_smul]
    dsimp [m]
    ring
  have hright_eq :
      (∫ x, 6 * (X x - m) ^ 2 ∂μ) =
        6 * Var[X; μ] := by
    rw [integral_const_mul, ← variance_eq_integral hX]
  rw [hleft_eq, hright_eq] at hi
  exact hi

theorem exp_half_gram_gap_lower
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : Ω → ℝ)
    (ht : AEMeasurable t μ)
    (hbound : ∀ᵐ x ∂μ, t x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :
    (8 / 15 : ℝ) *
        ((∫ x, Real.exp (-t x / 2) ^ 4 ∂μ) -
          (∫ x, Real.exp (-t x / 2) ∂μ) ^ 4) ≤
      ((∫ x, t x ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) /
        (1 + ∫ x, t x ^ 2 ∂μ) := by
  let X : Ω → ℝ := fun x => Real.exp (-t x / 2)
  have htLp : MemLp t 2 μ := memLp_of_bounded hbound ht.aestronglyMeasurable 2
  have hXmeas : Measurable (fun y : ℝ => Real.exp (-y / 2)) := by fun_prop
  have hXae : AEMeasurable X μ := hXmeas.aemeasurable.comp_aemeasurable ht
  have hXbound : ∀ᵐ x ∂μ, X x ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hbound] with x hx
    exact exp_half_bounds hx.1
  have hvar := exp_half_variance_supplier μ t ht hbound
  have hfour := fourth_moment_defect_le_six_variance μ X hXae hXbound
  have hvarT : Var[t; μ] =
      (∫ x, t x ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2 :=
    variance_eq_sub htLp
  have hXlp : MemLp X 2 μ :=
    memLp_of_bounded hXbound hXae.aestronglyMeasurable 2
  have hvarX : Var[X; μ] =
      (∫ x, X x ^ 2 ∂μ) - (∫ x, X x ∂μ) ^ 2 := variance_eq_sub hXlp
  have hnum :
      (2 / 3 : ℝ) *
          ((∫ x, X x ^ 4 ∂μ) - (∫ x, X x ∂μ) ^ 4) ≤ Var[t; μ] := by
    rw [hvarT]
    rw [hvarX] at hfour
    nlinarith [hvar, hfour]
  have hsecond : (∫ x, t x ^ 2 ∂μ) ≤ (1 / 4 : ℝ) := by
    have hle := integral_mono_ae htLp.integrable_sq
      (integrable_const (1 / 4 : ℝ))
      (hbound.mono fun x hx => by
        have hx0 := hx.1
        have hx1 := hx.2
        nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)])
    simpa [integral_const, probReal_univ] using hle
  have hden : 0 < 1 + ∫ x, t x ^ 2 ∂μ := by
    have : 0 ≤ ∫ x, t x ^ 2 ∂μ := by
      apply integral_nonneg (μ := μ)
      intro x
      exact sq_nonneg _
    linarith
  have hratio :
      (8 / 15 : ℝ) *
          ((∫ x, X x ^ 4 ∂μ) - (∫ x, X x ∂μ) ^ 4) ≤
        ((∫ x, t x ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) /
          (1 + ∫ x, t x ^ 2 ∂μ) := by
    by_cases hD : 0 ≤
        (∫ x, X x ^ 4 ∂μ) - (∫ x, X x ∂μ) ^ 4
    · apply (le_div_iff₀ hden).2
      have hdenle : 1 + ∫ x, t x ^ 2 ∂μ ≤ (5 / 4 : ℝ) := by linarith
      have hprod := mul_le_mul_of_nonneg_left hdenle
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 15) hD)
      nlinarith [hnum, hprod]
    · have hN : 0 ≤
          (∫ x, t x ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2 := by
        rw [← hvarT]
        exact variance_nonneg _ _
      have hleft : (8 / 15 : ℝ) *
          ((∫ x, X x ^ 4 ∂μ) - (∫ x, X x ∂μ) ^ 4) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge hD)
      have hright : 0 ≤
          ((∫ x, t x ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) /
            (1 + ∫ x, t x ^ 2 ∂μ) := div_nonneg hN hden.le
      exact hleft.trans hright
  simpa [X] using hratio

end
end RecognitionPhysics.Derivation.Foundation.WilsonExponentialVariance
