import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace RecognitionPhysics.Derivation.Foundation.WilsonAffineMomentGram

open MeasureTheory
noncomputable section

theorem gram_trace_det_identity (m₁ m₂ a c : ℝ) :
    (1 + m₂) * (a ^ 2 + 2 * m₁ * a * c + m₂ * c ^ 2) -
        (m₂ - m₁ ^ 2) * (a ^ 2 + c ^ 2) =
      (a + m₁ * c) ^ 2 + (m₁ * a + m₂ * c) ^ 2 := by
  ring

theorem gram_coercivity_from_det_trace (m₁ m₂ a c : ℝ)
    (hdet : 0 < m₂ - m₁ ^ 2) (htrace : 0 < 1 + m₂) :
    0 < (m₂ - m₁ ^ 2) / (1 + m₂) ∧
      ((m₂ - m₁ ^ 2) / (1 + m₂)) * (a ^ 2 + c ^ 2) ≤
        a ^ 2 + 2 * m₁ * a * c + m₂ * c ^ 2 := by
  have hsquares : 0 ≤ (a + m₁ * c) ^ 2 + (m₁ * a + m₂ * c) ^ 2 := by
    positivity
  have hmul :
      (m₂ - m₁ ^ 2) * (a ^ 2 + c ^ 2) ≤
        (1 + m₂) * (a ^ 2 + 2 * m₁ * a * c + m₂ * c ^ 2) := by
    have hid := gram_trace_det_identity m₁ m₂ a c
    linarith only [hid, hsquares]
  refine ⟨div_pos hdet htrace, ?_⟩
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ htrace).mpr
  simpa [mul_comm] using hmul

theorem affine_pointwise_bound (a c t : ℝ)
    (ht0 : 0 ≤ t) (htb : t ≤ (1 / 2 : ℝ)) :
    (a + c * t) ^ 2 ≤ (5 / 4 : ℝ) * (a ^ 2 + c ^ 2) := by
  have hnorm : 0 ≤ a ^ 2 + c ^ 2 := by positivity
  have hcs : 0 ≤ (c - a * t) ^ 2 := sq_nonneg _
  have hbase : (a + c * t) ^ 2 ≤ (1 + t ^ 2) * (a ^ 2 + c ^ 2) := by
    nlinarith [hcs]
  have hfactor : 1 + t ^ 2 ≤ (5 / 4 : ℝ) := by
    have hprod : 0 ≤ t * ((1 / 2 : ℝ) - t) :=
      mul_nonneg ht0 (sub_nonneg.mpr htb)
    nlinarith [hprod]
  exact hbase.trans (mul_le_mul_of_nonneg_right hfactor hnorm)

theorem integral_affine_square_eq_moment
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : Ω → ℝ) (a c : ℝ)
    (ht : Integrable t μ)
    (ht2 : Integrable (fun x => (t x) ^ 2) μ) :
    (∫ x, (a + c * t x) ^ 2 ∂μ) =
      a ^ 2 + 2 * (∫ x, t x ∂μ) * a * c +
        (∫ x, (t x) ^ 2 ∂μ) * c ^ 2 := by
  have hconst : Integrable (fun _ : Ω => a ^ 2) μ := integrable_const _
  have hlin : Integrable (fun x => (2 * a * c) * t x) μ :=
    ht.const_mul _
  have hquad : Integrable (fun x => c ^ 2 * (t x) ^ 2) μ :=
    ht2.const_mul _
  have heq : (fun x => (a + c * t x) ^ 2) =
      (fun x => a ^ 2 + (2 * a * c) * t x + c ^ 2 * (t x) ^ 2) := by
    funext x
    ring
  rw [heq]
  rw [integral_add
    (f := fun x => a ^ 2 + (2 * a * c) * t x)
    (g := fun x => c ^ 2 * (t x) ^ 2) (hconst.add hlin) hquad]
  rw [integral_add
    (f := fun _ : Ω => a ^ 2)
    (g := fun x => (2 * a * c) * t x) hconst hlin,
    integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem integral_gram_coercivity
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : Ω → ℝ) (a c : ℝ)
    (ht : Integrable t μ)
    (ht2 : Integrable (fun x => (t x) ^ 2) μ)
    (hdet : 0 < (∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) :
    0 < ((∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) /
        (1 + ∫ x, (t x) ^ 2 ∂μ) ∧
      (((∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) /
        (1 + ∫ x, (t x) ^ 2 ∂μ)) * (a ^ 2 + c ^ 2) ≤
        ∫ x, (a + c * t x) ^ 2 ∂μ := by
  have hmoment_nonneg : 0 ≤ ∫ x, (t x) ^ 2 ∂μ := by
    apply integral_nonneg
    intro x
    positivity
  have htrace : 0 < 1 + ∫ x, (t x) ^ 2 ∂μ := by
    linarith
  have hgram := gram_coercivity_from_det_trace
    (∫ x, t x ∂μ) (∫ x, (t x) ^ 2 ∂μ) a c hdet htrace
  rw [integral_affine_square_eq_moment μ t a c ht ht2]
  exact hgram

theorem affine_evaluation_bound
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (t : Ω → ℝ) (a c : ℝ)
    (ht : Integrable t μ)
    (ht2 : Integrable (fun x => (t x) ^ 2) μ)
    (hdet : 0 < (∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2)
    (hgap : (1 / 20000 : ℝ) <
      ((∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) /
        (1 + ∫ x, (t x) ^ 2 ∂μ))
    (htb : ∀ x, t x ∈ Set.Icc (0 : ℝ) (1 / 2 : ℝ)) :
    ∀ x, (a + c * t x) ^ 2 ≤
      25000 * (∫ x, (a + c * t x) ^ 2 ∂μ) := by
  have hgram := integral_gram_coercivity μ t a c ht ht2 hdet
  let gramGap := ((∫ x, (t x) ^ 2 ∂μ) - (∫ x, t x ∂μ) ^ 2) /
    (1 + ∫ x, (t x) ^ 2 ∂μ)
  have hcoercive : gramGap * (a ^ 2 + c ^ 2) ≤
      ∫ x, (a + c * t x) ^ 2 ∂μ := by
    exact hgram.2
  have hnorm : 0 ≤ a ^ 2 + c ^ 2 := by positivity
  have hlow : (1 / 20000 : ℝ) * (a ^ 2 + c ^ 2) ≤
      ∫ x, (a + c * t x) ^ 2 ∂μ := by
    apply (mul_le_mul_of_nonneg_right (le_of_lt hgap) hnorm).trans
    exact hcoercive
  have hscaled := mul_le_mul_of_nonneg_left hlow
    (by norm_num : (0 : ℝ) ≤ 25000)
  intro x
  have hp := affine_pointwise_bound a c (t x) (htb x).1 (htb x).2
  have heval : (5 / 4 : ℝ) * (a ^ 2 + c ^ 2) ≤
      25000 * (∫ x, (a + c * t x) ^ 2 ∂μ) := by
    nlinarith [hscaled]
  exact hp.trans heval

end
end RecognitionPhysics.Derivation.Foundation.WilsonAffineMomentGram
