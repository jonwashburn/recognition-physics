import Mathlib.MeasureTheory.Measure.CharacteristicFunction

namespace RecognitionPhysics.Consciousness.PositiveFrequencyQuadratureUniqueness

open MeasureTheory ComplexConjugate

noncomputable section

theorem charFun_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (s : ℝ) : charFun (μ + ν) s = charFun μ s + charFun ν s := by
  simp only [charFun_eq_integral_innerProbChar]
  exact integral_add_measure
    (BoundedContinuousFunction.integrable μ _) (BoundedContinuousFunction.integrable ν _)

theorem charFun_reflect (μ : Measure ℝ) (s : ℝ) :
    charFun (μ.map (fun r => -r)) s = conj (charFun μ s) := by
  simpa only [neg_one_mul, charFun_neg] using charFun_map_mul (μ := μ) (-1) s

theorem positive_restriction (μ : Measure ℝ) (hμ : μ (Set.Iic 0) = 0) :
    μ.restrict (Set.Ioi 0) = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simpa only [Set.mem_Ioi, not_lt] using hμ

theorem reflected_positive_restriction (μ : Measure ℝ) (hμ : μ (Set.Iic 0) = 0) :
    (μ.map (fun r => -r)).restrict (Set.Ioi 0) = 0 := by
  apply Measure.restrict_eq_zero.mpr
  rw [Measure.map_apply measurable_neg measurableSet_Ioi]
  apply measure_mono_null _ hμ
  intro x hx
  change 0 < -x at hx
  change x ≤ 0
  exact le_of_lt (neg_pos.mp hx)

theorem ext_of_charFun_re (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Iic 0) = 0) (hν : ν (Set.Iic 0) = 0)
    (h : ∀ s : ℝ, (charFun μ s).re = (charFun ν s).re) : μ = ν := by
  have he : μ + μ.map (fun r => -r) = ν + ν.map (fun r => -r) := by
    apply Measure.ext_of_charFun
    funext s
    rw [charFun_add, charFun_add, charFun_reflect, charFun_reflect]
    apply Complex.ext
    · simpa only [Complex.add_re, Complex.conj_re] using congrArg (fun x => x + x) (h s)
    · simp
  have hr := congrArg (fun ρ : Measure ℝ => ρ.restrict (Set.Ioi 0)) he
  simpa only [Measure.restrict_add, positive_restriction μ hμ,
    positive_restriction ν hν, reflected_positive_restriction μ hμ,
    reflected_positive_restriction ν hν, add_zero] using hr

theorem ext_of_charFun_im (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Set.Iic 0) = 0) (hν : ν (Set.Iic 0) = 0)
    (h : ∀ s : ℝ, (charFun μ s).im = (charFun ν s).im) : μ = ν := by
  have he : μ + ν.map (fun r => -r) = ν + μ.map (fun r => -r) := by
    apply Measure.ext_of_charFun
    funext s
    rw [charFun_add, charFun_add, charFun_reflect, charFun_reflect]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re]
      exact add_comm _ _
    · simp only [Complex.add_im, Complex.conj_im, h s]
  have hr := congrArg (fun ρ : Measure ℝ => ρ.restrict (Set.Ioi 0)) he
  simpa only [Measure.restrict_add, positive_restriction μ hμ,
    positive_restriction ν hν, reflected_positive_restriction μ hμ,
    reflected_positive_restriction ν hν, add_zero] using hr

end

end RecognitionPhysics.Consciousness.PositiveFrequencyQuadratureUniqueness
