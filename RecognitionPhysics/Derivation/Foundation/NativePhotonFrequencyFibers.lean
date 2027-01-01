import RecognitionPhysics.Derivation.Foundation.NativePhotonAngleCosFibers
import Mathlib.MeasureTheory.Measure.Prod

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFrequencyFibers

open MeasureTheory NativePhotonDispersion NativePhotonMomentumMeasure
open NativePhotonAngleCosFibers

noncomputable section

theorem frequency_eq_iff_latticeSymbol_eq {CE : ℝ} (hCE : 0 < CE)
    (k l : Momentum) :
    frequency CE k = frequency CE l ↔ latticeSymbol k = latticeSymbol l := by
  unfold frequency
  constructor
  · intro h
    have hscale : (2 * CE : ℝ) ≠ 0 := by positivity
    have harg := Real.arsinh_injective (mul_left_cancel₀ hscale h)
    have hroot : Real.sqrt (latticeSymbol k) = Real.sqrt (latticeSymbol l) := by
      linarith
    exact (Real.sqrt_inj (latticeSymbol_nonneg k) (latticeSymbol_nonneg l)).mp hroot
  · intro h
    rw [h]

theorem frequency_cons_eq_implies_cos_eq {CE : ℝ} (hCE : 0 < CE)
    (q : Fin 2 → ℝ) (x y : ℝ)
    (h : frequency CE (Fin.cons x q) = frequency CE (Fin.cons y q)) :
    Real.cos x = Real.cos y := by
  have hs := (frequency_eq_iff_latticeSymbol_eq hCE _ _).mp h
  simp only [latticeSymbol, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hs
  linarith

theorem frequency_line_ae_ne {CE : ℝ} (hCE : 0 < CE)
    (q : Fin 2 → ℝ) (w : ℝ) :
    ∀ᵐ x ∂angleMeasure, frequency CE (Fin.cons x q) ≠ w := by
  by_cases h : ∃ y : ℝ, frequency CE (Fin.cons y q) = w
  · obtain ⟨y, hy⟩ := h
    filter_upwards [cosine_ae_ne (Real.cos y)] with x hx
    intro hfreq
    exact hx (frequency_cons_eq_implies_cos_eq hCE q x y (hfreq.trans hy.symm))
  · exact Filter.Eventually.of_forall fun x hx => h ⟨x, hx⟩

theorem frequency_ae_ne {CE : ℝ} (hCE : 0 < CE) (w : ℝ) :
    ∀ᵐ k ∂momentumMeasure, frequency CE k ≠ w := by
  let μ₂ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ => angleMeasure)
  let e : Momentum ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have he : MeasurePreserving e momentumMeasure (angleMeasure.prod μ₂) := by
    simpa [momentumMeasure, μ₂, e] using
      (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => angleMeasure) 0)
  have hmeas : MeasurableSet
      {z : ℝ × (Fin 2 → ℝ) | frequency CE (e.symm z) ≠ w} :=
    ((frequency_continuous CE).measurable.comp e.symm.measurable)
      (measurableSet_singleton w).compl
  have hslice (q : Fin 2 → ℝ) :
      ∀ᵐ x ∂angleMeasure, frequency CE (e.symm (x, q)) ≠ w := by
    simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero'] using
      frequency_line_ae_ne hCE q w
  have hprod : ∀ᵐ z ∂angleMeasure.prod μ₂,
      frequency CE (e.symm z) ≠ w := by
    apply (Measure.ae_prod_iff_ae_ae hmeas).2
    exact (Measure.ae_ae_comm hmeas).2 (Filter.Eventually.of_forall hslice)
  have hfreq_meas : MeasurableSet {k : Momentum | frequency CE k ≠ w} :=
    (frequency_continuous CE).measurable (measurableSet_singleton w).compl
  rw [← he.symm.map_eq]
  exact (ae_map_iff he.symm.measurable.aemeasurable hfreq_meas).2 hprod

theorem photon_phase_ae_ne_one {CE : ℝ} (hCE : 0 < CE)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ k ∂momentumMeasure,
      Complex.exp (Complex.I * (-(t * frequency CE k) : ℝ)) ≠ 1 := by
  have hall : ∀ᵐ k ∂momentumMeasure, ∀ n : ℤ,
      frequency CE k ≠ -((n : ℝ) * (2 * Real.pi)) / t :=
    ae_all_iff.mpr fun n => frequency_ae_ne hCE _
  filter_upwards [hall] with k hk
  intro he
  have hreal := congrArg Complex.re he
  have hc : Real.cos (-(t * frequency CE k)) = 1 := by
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re] at hreal
    simpa using hreal
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc
  apply hk n
  apply (eq_div_iff ht.ne').2
  nlinarith [hn]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFrequencyFibers
