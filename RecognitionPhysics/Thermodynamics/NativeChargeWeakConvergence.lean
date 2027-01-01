import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

noncomputable section
namespace RecognitionPhysics.Thermodynamics.NativeChargeWeakConvergence
open Filter MeasureTheory
open scoped Topology ENNReal

theorem tight_of_coercive_integral_bound (μ : ℕ → ProbabilityMeasure ℝ)
    (f : ℝ → ℝ) (C : ℝ) (hdom : ∀ x, |x| ≤ f x)
    (hint : ∀ n, Integrable f (μ n : Measure ℝ))
    (hbound : ∀ n, (∫ x, f x ∂(μ n : Measure ℝ)) ≤ C) :
    IsTightMeasureSet
      {((ρ : ProbabilityMeasure ℝ) : Measure ℝ) | ρ ∈ Set.range μ} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases he : ε = ∞
  · exact ⟨∅, isCompact_empty, fun _ _ => he ▸ le_top⟩
  have hepos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' he
  let R := (|C| + 1) / ε.toReal
  have hR : 0 < R := div_pos (by positivity) hepos
  refine ⟨Set.Icc (-R) R, isCompact_Icc, ?_⟩
  rintro _ ⟨_, ⟨n,rfl⟩, rfl⟩
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) he).mp
  have hmono : (μ n : Measure ℝ).real (Set.Icc (-R) R)ᶜ ≤
      (μ n : Measure ℝ).real {x | R ≤ f x} := by
    apply measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    have habs : R < |x| := by
      simpa only [Set.mem_compl_iff, Set.mem_Icc, ← abs_le, not_le] using hx
    exact le_trans habs.le (hdom x)
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun x => (abs_nonneg x).trans (hdom x))) (hint n) R
  have hmul : R * (μ n : Measure ℝ).real (Set.Icc (-R) R)ᶜ ≤ C :=
    (mul_le_mul_of_nonneg_left hmono hR.le).trans (hm.trans (hbound n))
  have hRC : R * ε.toReal = |C| + 1 := by
    dsimp [R]
    exact div_mul_cancel₀ _ hepos.ne'
  change (μ n : Measure ℝ).real (Set.Icc (-R) R)ᶜ ≤ ε.toReal
  nlinarith [le_abs_self C]

theorem weakLimit_of_tight_charFun (μ : ℕ → ProbabilityMeasure ℝ)
    (ν : ProbabilityMeasure ℝ)
    (htight : IsTightMeasureSet
      {((ρ : ProbabilityMeasure ℝ) : Measure ℝ) | ρ ∈ Set.range μ})
    (hchar : ∀ t : ℝ, Tendsto (fun n => charFun (μ n : Measure ℝ) t)
      atTop (𝓝 (charFun (ν : Measure ℝ) t))) :
    Tendsto μ atTop (𝓝 ν) := by
  have hc := isCompact_closure_of_isTightMeasureSet htight
  apply hc.tendsto_nhds_of_unique_mapClusterPt
    (Filter.Eventually.of_forall (fun n => subset_closure (Set.mem_range_self n)))
  intro ρ _ hρ
  apply Subtype.ext
  change (ρ : Measure ℝ) = (ν : Measure ℝ)
  apply Measure.ext_of_charFun
  funext t
  have hcont : Tendsto (fun σ : ProbabilityMeasure ℝ => charFun (σ : Measure ℝ) t)
      (𝓝 ρ) (𝓝 (charFun (ρ : Measure ℝ) t)) := by
    simpa only [charFun_eq_integral_innerProbChar] using
      (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
        (tendsto_id : Tendsto (id : ProbabilityMeasure ℝ → ProbabilityMeasure ℝ)
          (𝓝 ρ) (𝓝 ρ)) (BoundedContinuousFunction.innerProbChar t)
  letI : (𝓝 ρ ⊓ Filter.map μ atTop).NeBot := hρ
  have hright : Tendsto (fun σ : ProbabilityMeasure ℝ => charFun (σ : Measure ℝ) t)
      (Filter.map μ atTop) (𝓝 (charFun (ν : Measure ℝ) t)) := by
    simpa only [tendsto_map'_iff, Function.comp_def] using hchar t
  exact tendsto_nhds_unique (hcont.mono_left inf_le_left)
    (hright.mono_left inf_le_right)

end RecognitionPhysics.Thermodynamics.NativeChargeWeakConvergence
