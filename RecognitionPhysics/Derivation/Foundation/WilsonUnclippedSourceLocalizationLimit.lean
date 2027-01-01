import RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

namespace RecognitionPhysics.Derivation.Foundation.WilsonUnclippedSourceLocalizationLimit

open Filter
open MeasureTheory
open scoped Topology

noncomputable section

structure ClippingLimitData where
  actual : ℕ → ℝ
  cutoffError : ℕ → ℕ → ℝ
  clippedEnergy : ℕ → ℕ → ℝ
  cutoffBound : ℕ → ℝ
  actual_nonneg : ∀ n, 0 ≤ actual n
  cutoffError_nonneg : ∀ m n, 0 ≤ cutoffError m n
  clippedEnergy_nonneg : ∀ m n, 0 ≤ clippedEnergy m n
  cutoffBound_nonneg : ∀ m, 0 ≤ cutoffBound m
  comparison : ∀ m n,
    actual n ≤ 2 * cutoffError m n + 2 * clippedEnergy m n
  cutoffErrorBound : ∀ m n, cutoffError m n ≤ cutoffBound m
  clippedEnergy_tendsto : ∀ m,
    Tendsto (clippedEnergy m) atTop (nhds 0)
  cutoffBound_tendsto : Tendsto cutoffBound atTop (nhds 0)

theorem clipping_energy_tendsto_zero (D : ClippingLimitData) :
    Tendsto D.actual atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε4 : 0 < ε / 4 := by linarith
  have hbound_event :
      ∀ᶠ m : ℕ in atTop, dist (D.cutoffBound m) 0 < ε / 4 := by
    exact D.cutoffBound_tendsto.eventually (Metric.ball_mem_nhds 0 hε4)
  obtain ⟨m, hm⟩ := (eventually_atTop.1 hbound_event)
  have hm0 : dist (D.cutoffBound m) 0 < ε / 4 := hm m le_rfl
  have hbound_m : D.cutoffBound m < ε / 4 := by
    simpa [Real.dist_eq, abs_of_nonneg (D.cutoffBound_nonneg m)] using hm0
  have hclipped_event :
      ∀ᶠ n : ℕ in atTop, dist (D.clippedEnergy m n) 0 < ε / 4 := by
    exact (D.clippedEnergy_tendsto m).eventually
      (Metric.ball_mem_nhds 0 hε4)
  have hall : ∀ᶠ n : ℕ in atTop, dist (D.actual n) 0 < ε := by
    filter_upwards [hclipped_event] with n hn
    have hclipped : D.clippedEnergy m n < ε / 4 := by
      simpa [Real.dist_eq, abs_of_nonneg (D.clippedEnergy_nonneg m n)] using hn
    have herr : D.cutoffError m n ≤ D.cutoffBound m :=
      D.cutoffErrorBound m n
    have hactual : D.actual n < ε := by
      have hcmp := D.comparison m n
      have herr_nonneg := D.cutoffError_nonneg m n
      nlinarith
    simpa [Real.dist_eq, abs_of_nonneg (D.actual_nonneg n)] using hactual
  exact eventually_atTop.1 hall

structure ExplicitControlLimitData where
  target : ℕ → ℝ
  control : ℕ → ℝ
  coefficient : ℝ
  target_nonneg : ∀ n, 0 ≤ target n
  control_nonneg : ∀ n, 0 ≤ control n
  coefficient_pos : 0 < coefficient
  interpolation_bound : ∀ n, target n ≤ coefficient * control n
  control_tendsto : Tendsto control atTop (nhds 0)

theorem target_tendsto_zero_of_explicit_control_bound
    (D : ExplicitControlLimitData) :
    Tendsto D.target atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hscale : 0 < ε / D.coefficient := div_pos hε D.coefficient_pos
  have hcontrol_event :
      ∀ᶠ n : ℕ in atTop,
        dist (D.control n) 0 < ε / D.coefficient := by
    exact D.control_tendsto.eventually (Metric.ball_mem_nhds 0 hscale)
  have hall : ∀ᶠ n : ℕ in atTop, dist (D.target n) 0 < ε := by
    filter_upwards [hcontrol_event] with n hn
    have hcontrol : D.control n < ε / D.coefficient := by
      simpa [Real.dist_eq, abs_of_nonneg (D.control_nonneg n)] using hn
    have htarget := D.interpolation_bound n
    have htarget_lt : D.target n < ε := by
      have hmul : D.coefficient * D.control n < ε := by
        simpa [mul_comm] using (lt_div_iff₀ D.coefficient_pos).mp hcontrol
      linarith
    simpa [Real.dist_eq, abs_of_nonneg (D.target_nonneg n)] using htarget_lt
  exact eventually_atTop.1 hall

theorem weighted_source_transfer_tendsto_zero
    (target control : ℕ → ℝ) (coefficient : ℝ)
    (htarget_nonneg : ∀ n, 0 ≤ target n)
    (hcontrol_nonneg : ∀ n, 0 ≤ control n)
    (hcoefficient_pos : 0 < coefficient)
    (htransfer : ∀ n, target n ≤ coefficient * control n)
    (hcontrol : Tendsto control atTop (nhds 0)) :
    Tendsto target atTop (nhds 0) :=
  target_tendsto_zero_of_explicit_control_bound
    { target := target
      control := control
      coefficient := coefficient
      target_nonneg := htarget_nonneg
      control_nonneg := hcontrol_nonneg
      coefficient_pos := hcoefficient_pos
      interpolation_bound := htransfer
      control_tendsto := hcontrol }

def ennrealMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ENNReal) (p : ℝ) : ENNReal :=
  ∫⁻ ω, X ω ^ p ∂μ

private theorem interpolation_exponents
    {a r b : ℝ} (ha : 0 < a) (har : a < r) (hrb : r < b) :
    let θ := (b - r) / (b - a)
    let φ := (r - a) / (b - a)
    0 ≤ θ ∧ 0 ≤ φ ∧ θ + φ = 1 ∧ a * θ + b * φ = r := by
  dsimp
  have hba : 0 < b - a := by linarith
  have hθ : 0 ≤ (b - r) / (b - a) :=
    div_nonneg (by linarith) hba.le
  have hφ : 0 ≤ (r - a) / (b - a) :=
    div_nonneg (by linarith) hba.le
  have hsum : (b - r) / (b - a) + (r - a) / (b - a) = 1 := by
    field_simp
    ring
  have hexp : a * ((b - r) / (b - a)) +
      b * ((r - a) / (b - a)) = r := by
    field_simp
    ring
  exact ⟨hθ, hφ, hsum, hexp⟩

theorem ennreal_moment_interpolation_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ENNReal)
    {a r b : ℝ} (ha : 0 < a) (har : a < r) (hrb : r < b)
    (hX : ∀ n, AEMeasurable (X n) μ)
    (hlow : Tendsto (fun n => ennrealMoment μ (X n) a)
      atTop (nhds 0))
    (hhigh : ∃ C : ENNReal, C ≠ ⊤ ∧
      ∀ n, ennrealMoment μ (X n) b ≤ C) :
    Tendsto (fun n => ennrealMoment μ (X n) r) atTop (nhds 0) := by
  obtain ⟨C, hCtop, hhigh⟩ := hhigh
  obtain ⟨hθ, hφ, hsum, hexp⟩ := interpolation_exponents ha har hrb
  have hupper : Tendsto
      (fun n => ennrealMoment μ (X n) a ^ ((b - r) / (b - a)) *
        C ^ ((r - a) / (b - a))) atTop (nhds 0) := by
    have hcpow : C ^ ((r - a) / (b - a)) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hφ hCtop
    have hc := ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos
      (c := C ^ ((r - a) / (b - a))) hcpow
      (show 0 < (b - r) / (b - a) by
        exact div_pos (by linarith) (by linarith))
    have hm := hc.comp hlow
    simpa [mul_comm] using hm
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper
  · intro n
    exact zero_le _
  · intro n
    change ennrealMoment μ (X n) r ≤
      ennrealMoment μ (X n) a ^ ((b - r) / (b - a)) *
        C ^ ((r - a) / (b - a))
    have hfa : AEMeasurable (fun ω => X n ω ^ a) μ :=
      (hX n).pow_const a
    have hfb : AEMeasurable (fun ω => X n ω ^ b) μ :=
      (hX n).pow_const b
    have hh := ENNReal.lintegral_mul_norm_pow_le
      (μ := μ) hfa hfb hθ hφ hsum
    have hleft : ennrealMoment μ (X n) r =
        ∫⁻ ω, (X n ω ^ a) ^ ((b - r) / (b - a)) *
          (X n ω ^ b) ^ ((r - a) / (b - a)) ∂μ := by
      unfold ennrealMoment
      apply lintegral_congr
      intro ω
      calc
        X n ω ^ r = X n ω ^
            (a * ((b - r) / (b - a)) +
              b * ((r - a) / (b - a))) := by rw [hexp]
        _ = X n ω ^ (a * ((b - r) / (b - a))) *
            X n ω ^ (b * ((r - a) / (b - a))) := by
          exact ENNReal.rpow_add_of_nonneg _ _
            (mul_nonneg ha.le hθ)
            (mul_nonneg (le_of_lt (lt_trans ha (lt_trans har hrb))) hφ)
        _ = (X n ω ^ a) ^ ((b - r) / (b - a)) *
            (X n ω ^ b) ^ ((r - a) / (b - a)) := by
          rw [ENNReal.rpow_mul, ENNReal.rpow_mul]
    rw [hleft]
    calc
      _ ≤ ennrealMoment μ (X n) a ^ ((b - r) / (b - a)) *
          ennrealMoment μ (X n) b ^ ((r - a) / (b - a)) := hh
      _ ≤ ennrealMoment μ (X n) a ^ ((b - r) / (b - a)) *
          C ^ ((r - a) / (b - a)) := by
        exact mul_le_mul_left'
          (ENNReal.rpow_le_rpow (hhigh n) hφ) _

theorem ennreal_moment_lower_exponent_tendsto_zero
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hprob : μ Set.univ = 1)
    (X : ℕ → Ω → ENNReal) {r a : ℝ} (hr : 0 < r) (hra : r ≤ a)
    (hX : ∀ n, AEMeasurable (X n) μ)
    (hlow : Tendsto (fun n => ennrealMoment μ (X n) a)
      atTop (nhds 0)) :
    Tendsto (fun n => ennrealMoment μ (X n) r) atTop (nhds 0) := by
  have ha : 0 < a := lt_of_lt_of_le hr hra
  have hratio_pos : 0 < r / a := div_pos hr ha
  let φ := 1 - r / a
  have hφ : 0 ≤ φ := by
    dsimp [φ]
    exact sub_nonneg.mpr ((div_le_iff₀ ha).2 (by simpa using hra))
  have hsum : r / a + φ = 1 := by
    dsimp [φ]
    ring
  have hupper : Tendsto
      (fun n => ennrealMoment μ (X n) a ^ (r / a)) atTop (nhds 0) := by
    simpa [ENNReal.zero_rpow_of_pos hratio_pos] using
      hlow.ennrpow_const (r / a)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper
  · intro n
    exact zero_le _
  · intro n
    change ennrealMoment μ (X n) r ≤
      ennrealMoment μ (X n) a ^ (r / a)
    have hfa : AEMeasurable (fun ω => X n ω ^ a) μ :=
      (hX n).pow_const a
    have hfb : AEMeasurable (fun _ : Ω => (1 : ENNReal)) μ :=
      measurable_const.aemeasurable
    have hh := ENNReal.lintegral_mul_norm_pow_le
      (μ := μ) hfa hfb hratio_pos.le hφ hsum
    have hleft : ennrealMoment μ (X n) r =
        ∫⁻ ω, (X n ω ^ a) ^ (r / a) *
          (1 : ENNReal) ^ φ ∂μ := by
      unfold ennrealMoment
      apply lintegral_congr
      intro ω
      calc
        X n ω ^ r = X n ω ^ (a * (r / a)) := by
          rw [mul_div_cancel₀ _ ha.ne']
        _ = (X n ω ^ a) ^ (r / a) := by rw [ENNReal.rpow_mul]
        _ = (X n ω ^ a) ^ (r / a) * (1 : ENNReal) ^ φ := by simp
    rw [hleft]
    calc
      _ ≤ ennrealMoment μ (X n) a ^ (r / a) *
          (∫⁻ _ : Ω, (1 : ENNReal) ^ (1 : ℝ) ∂μ) ^ φ := by
        simpa [ennrealMoment] using hh
      _ = ennrealMoment μ (X n) a ^ (r / a) := by simp [hprob]

end
end RecognitionPhysics.Derivation.Foundation.WilsonUnclippedSourceLocalizationLimit
