import RecognitionPhysics.Derivation.Foundation.HylleraasSpatial
import Mathlib.MeasureTheory.Constructions.HaarToSphere

namespace RecognitionPhysics.Derivation.Foundation.HylleraasOuter

open MeasureTheory Set HylleraasPlanar HylleraasSpatial AtomicForms Metric

noncomputable section

theorem lintegral_fun_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ = μ.toSphere univ *
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (Module.finrank ℝ E - 1)) * f y := by
  calc ∫⁻ x, f ‖x‖ ∂μ
      = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.1‖ ∂(μ.comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x => f ‖x‖),
          restrict_compl_singleton]
    _ = ∫⁻ p, f p.2.1 ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
        have h := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (fun p => f p.2.1)
        simpa using h
    _ = μ.toSphere univ *
          ∫⁻ r, f r.1 ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
        have hm : Measurable fun p : (sphere (0 : E) 1) × (Ioi (0 : ℝ)) => f p.2.1 :=
          (hf.comp measurable_subtype_coe).comp measurable_snd
        rw [lintegral_prod _ hm.aemeasurable]
        simp only [lintegral_const]
        rw [mul_comm]
    _ = _ := by
        congr 1
        have hd : Measurable fun r : Ioi (0 : ℝ) =>
            ENNReal.ofReal (r.1 ^ (Module.finrank ℝ E - 1)) :=
          ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
        have hfr : Measurable fun r : Ioi (0 : ℝ) => f r.1 := hf.comp measurable_subtype_coe
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _ hd hfr]
        simp only [Pi.mul_apply]
        exact lintegral_subtype_comap measurableSet_Ioi
          (fun y : ℝ => ENNReal.ofReal (y ^ (Module.finrank ℝ E - 1)) * f y)

def C₃ : ENNReal := (volume : Measure (Space 3)).toSphere univ

theorem finrank_space3 : Module.finrank ℝ (Space 3) = 3 := finrank_euclideanSpace_fin

theorem radial3 (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ x : Space 3, f ‖x‖ = C₃ * ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ 2) * f y := by
  rw [lintegral_fun_norm volume f hf, finrank_space3]
  rfl

theorem outer_hylleraas (F : ℝ → ℝ → ℝ → ENNReal)
    (hF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    ∫⁻ x : Space 3, ∫⁻ y : Space 3, F ‖x‖ ‖y‖ ‖x - y‖ =
      C₃ * ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a *
          ∫⁻ q in tri a, ENNReal.ofReal (q 0 * q 1) * F a (q 0) (q 1) := by
  set Φ : ℝ → ENNReal := fun a => ∫⁻ y : Space 3, F a ‖y‖ ‖a • e₀ - y‖ with hΦ
  have hrot : ∀ x : Space 3, ∫⁻ y, F ‖x‖ ‖y‖ ‖x - y‖ = Φ ‖x‖ := fun x =>
    lintegral_rotate_to_axis (fun s t => F ‖x‖ s t) x
  have hjoint : Measurable fun p : ℝ × Space 3 => F p.1 ‖p.2‖ ‖p.1 • e₀ - p.2‖ :=
    hF.comp (f := fun p : ℝ × Space 3 => (p.1, ‖p.2‖, ‖p.1 • e₀ - p.2‖)) (by fun_prop)
  have hΦm : Measurable Φ := hjoint.lintegral_prod_right'
  have hGa : ∀ a, Measurable (Function.uncurry (F a)) := fun a =>
    hF.comp (f := fun p : ℝ × ℝ => (a, p.1, p.2)) (by fun_prop)
  rw [lintegral_congr hrot, radial3 Φ hΦm, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  have ha' : (0 : ℝ) < a := ha
  have hin := inner_on_axis (F a) (hGa a) ha'
  simp only [hΦ]
  rw [show a ^ 2 = a * a by ring, ENNReal.ofReal_mul ha'.le, mul_assoc, hin]
  ring

end

end RecognitionPhysics.Derivation.Foundation.HylleraasOuter
