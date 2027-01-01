import RecognitionPhysics.Derivation.Foundation.NativePhotonCausalLimit
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSpectralWindow

open MeasureTheory Set
noncomputable section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

def response (finite : Set α) (M : α → ℝ) (s : ℝ) : α → ℝ :=
  finite.indicator fun x => s / ((M x) ^ 2 + s)

omit [MeasurableSpace α] in
theorem response_nonneg (finite : Set α) (M : α → ℝ) {s : ℝ} (hs : 0 < s) (x : α) :
    0 ≤ response finite M s x := by
  by_cases hx : x ∈ finite
  · simp only [response, indicator_of_mem hx]
    positivity
  · simp [response, hx]

omit [MeasurableSpace α] in
theorem response_le_one (finite : Set α) (M : α → ℝ) {s : ℝ} (hs : 0 < s) (x : α) :
    response finite M s x ≤ 1 := by
  by_cases hx : x ∈ finite
  · simp only [response, indicator_of_mem hx]
    apply (div_le_one (by positivity)).mpr
    nlinarith [sq_nonneg (M x)]
  · simp [response, hx]

theorem response_integrable {finite : Set α} (hf : MeasurableSet finite)
    {M : α → ℝ} (hM : Measurable M) {s : ℝ} (hs : 0 < s) :
    Integrable (response finite M s) μ := by
  apply (integrable_const (1 : ℝ)).mono'
  · exact ((measurable_const.div ((hM.pow_const 2).add measurable_const)).indicator hf).aestronglyMeasurable
  · exact ae_of_all μ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (response_nonneg finite M hs x)]
      exact response_le_one finite M hs x

theorem low_window_mass {finite : Set α} (hf : MeasurableSet finite)
    {M : α → ℝ} (hM : Measurable M) (hpos : ∀ x ∈ finite, 0 ≤ M x)
    {K : ℝ} (hK : 0 < K) :
    (∫ x, response finite M (K ^ 2) x ∂μ) ≤
      μ.real {x | x ∈ finite ∧ M x ≤ 32 * K} + 1 / 1025 := by
  let A := {x | x ∈ finite ∧ M x ≤ 32 * K}
  have hA : MeasurableSet A := hf.inter (hM measurableSet_Iic)
  have hi := (integrable_const (1 : ℝ) (μ := μ)).indicator hA
  have hb := integral_mono (response_integrable hf hM (sq_pos_of_pos hK))
    (hi.add (integrable_const (1 / 1025 : ℝ))) (fun x => ?_)
  · simp only [Pi.add_apply] at hb
    simpa only [integral_add hi (integrable_const (1 / 1025 : ℝ)),
      integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one,
      integral_const, probReal_univ, one_smul, one_mul] using hb
  · simp only [Pi.add_apply]
    by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx]
      linarith [response_le_one finite M (sq_pos_of_pos hK) x]
    · simp only [indicator_of_notMem hx, zero_add]
      by_cases hxf : x ∈ finite
      · have hlarge : 32 * K < M x := lt_of_not_ge fun h => hx ⟨hxf, h⟩
        simp only [response, indicator_of_mem hxf]
        apply (div_le_iff₀ (by positivity : 0 < (M x)^2 + K^2)).mpr
        nlinarith [mul_nonneg (show 0 ≤ M x - 32*K by linarith)
          (show 0 ≤ M x + 32*K by linarith [hpos x hxf])]
      · simp [response, hxf]

theorem very_soft_mass {finite : Set α} (hf : MeasurableSet finite)
    {M : α → ℝ} (hM : Measurable M) (hpos : ∀ x ∈ finite, 0 ≤ M x)
    {K : ℝ} (hK : 0 < K)
    (hu : (∫ x, response finite M (K ^ 2 / 65536) x ∂μ) ≤ 1 / 65537) :
    μ.real {x | x ∈ finite ∧ M x < K / 64} ≤ 17 / 65537 := by
  let A := {x | x ∈ finite ∧ M x < K / 64}
  have hA : MeasurableSet A := hf.inter (hM measurableSet_Iio)
  have hi := (integrable_const (1 : ℝ) (μ := μ)).indicator hA
  have hr := response_integrable (μ := μ) hf hM
    (show 0 < K^2 / 65536 by positivity)
  have hb := integral_mono hi (hr.const_mul 17) (fun x => ?_)
  · simp only [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one,
      integral_const_mul] at hb
    change μ.real {x | x ∈ finite ∧ M x < K/64} ≤ _ at hb
    linarith
  · by_cases hx : x ∈ A
    · simp only [indicator_of_mem hx, response, indicator_of_mem hx.1]
      have hm := hpos x hx.1
      have hm' := hx.2
      have hsq : (M x)^2 ≤ K^2 / 4096 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ K / 64 - M x)
          (by linarith : 0 ≤ K / 64 + M x)]
      have hd : 0 < (M x)^2 + K^2/65536 := by positivity
      rw [← mul_div_assoc, le_div_iff₀ hd]
      nlinarith
    · simp only [indicator_of_notMem hx]
      exact mul_nonneg (by norm_num) (response_nonneg finite M (by positivity) x)

theorem mass_window_of_two_samples {finite : Set α} (hf : MeasurableSet finite)
    {M : α → ℝ} (hM : Measurable M) (hpos : ∀ x ∈ finite, 0 ≤ M x)
    {K : ℝ} (hK : 0 < K)
    (hl : (1 : ℝ) / 480 < ∫ x, response finite M (K^2) x ∂μ)
    (hu : (∫ x, response finite M (K^2/65536) x ∂μ) ≤ 1/65537) :
    (1 : ℝ)/1280 < μ.real {x | x ∈ finite ∧ K/64 ≤ M x ∧ M x ≤ 32*K} := by
  have hl' := low_window_mass (μ := μ) hf hM hpos hK
  have hu' := very_soft_mass hf hM hpos hK hu
  have hs : {x | x ∈ finite ∧ M x ≤ 32*K} ⊆
      {x | x ∈ finite ∧ M x < K/64} ∪
      {x | x ∈ finite ∧ K/64 ≤ M x ∧ M x ≤ 32*K} := by
    intro x hx
    by_cases h : M x < K/64
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨hx.1, le_of_not_gt h, hx.2⟩
  have hm := (measureReal_mono (μ := μ) hs).trans (measureReal_union_le _ _)
  linarith

def transferEnergy (M : ℝ) : ℝ := 2 * Real.arsinh (M/2)

theorem transferEnergy_bounds {M : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1) :
    M/2 ≤ transferEnergy M ∧ transferEnergy M ≤ M := by
  have hu := NativePhotonCausalLimit.arsinh_le_self (show 0 ≤ M/2 by positivity)
  have hl := NativePhotonCausalLimit.self_sub_arsinh_le_cube (show 0 ≤ M/2 by positivity)
  have hsq : M^2 ≤ 1 := by nlinarith
  have hc : M^3 ≤ M := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr hsq)]
  constructor <;> dsimp [transferEnergy] <;> nlinarith

theorem energy_window_of_two_samples {finite : Set α} (hf : MeasurableSet finite)
    {M : α → ℝ} (hM : Measurable M) (hpos : ∀ x ∈ finite, 0 ≤ M x)
    {K : ℝ} (hK : 0 < K) (hK1 : K ≤ 1/32)
    (hl : (1 : ℝ)/480 < ∫ x, response finite M (K^2) x ∂μ)
    (hu : (∫ x, response finite M (K^2/65536) x ∂μ) ≤ 1/65537) :
    (1 : ℝ)/1280 < μ.real {x | x ∈ finite ∧ K/128 ≤ transferEnergy (M x) ∧
      transferEnergy (M x) ≤ 32*K} := by
  apply (mass_window_of_two_samples hf hM hpos hK hl hu).trans_le
  apply measureReal_mono (h₂ := by finiteness)
  intro x hx
  have hb := transferEnergy_bounds (hpos x hx.1) (show M x ≤ 1 by linarith [hx.2.2])
  exact ⟨hx.1, by linarith [hx.2.1, hb.1], hb.2.trans hx.2.2⟩

def stieltjes (μ : Measure α) (finite : Set α) (M : α → ℝ) (s : ℝ) : ℝ :=
  ∫ x, finite.indicator (fun x => 1 / ((M x)^2 + s)) x ∂μ

omit [IsProbabilityMeasure μ] in
theorem integral_response_eq_stieltjes (finite : Set α) (M : α → ℝ) (s : ℝ) :
    (∫ x, response finite M s x ∂μ) = s * stieltjes μ finite M s := by
  rw [stieltjes, ← integral_const_mul]
  congr 1
  funext x
  by_cases hx : x ∈ finite <;> simp [response, hx, div_eq_mul_inv]

theorem energy_window_of_stieltjes_bounds {finite : Set α} (hf : MeasurableSet finite)
    {M : α → ℝ} (hM : Measurable M) (hpos : ∀ x ∈ finite, 0 ≤ M x)
    {K c : ℝ} (hK : 0 < K) (hK1 : K ≤ 1/32) (hc : (1 : ℝ)/240 < c)
    (hl : ∀ s : ℝ, 0 < s → s ≤ 4 → c/(s+K^2) ≤ stieltjes μ finite M s)
    (hu : ∀ s : ℝ, 0 < s → s ≤ 4 → stieltjes μ finite M s ≤ 1/(s+K^2)) :
    (1 : ℝ)/1280 < μ.real {x | x ∈ finite ∧ K/128 ≤ transferEnergy (M x) ∧
      transferEnergy (M x) ≤ 32*K} := by
  have hKsq : 0 < K^2 := sq_pos_of_pos hK
  have hKsq4 : K^2 ≤ 4 := by nlinarith
  apply energy_window_of_two_samples hf hM hpos hK hK1
  · rw [integral_response_eq_stieltjes]
    have h := mul_le_mul_of_nonneg_left (hl (K^2) hKsq hKsq4) hKsq.le
    have he : K^2 * (c/(K^2+K^2)) = c/2 := by field_simp; ring
    rw [he] at h
    linarith
  · rw [integral_response_eq_stieltjes]
    have hs : 0 < K^2/65536 := by positivity
    have hs4 : K^2/65536 ≤ 4 := by linarith
    have h := mul_le_mul_of_nonneg_left (hu (K^2/65536) hs hs4) hs.le
    have he : K^2/65536 * (1/(K^2/65536+K^2)) = 1/65537 := by
      field_simp
      nlinarith
    exact he ▸ h

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonSpectralWindow
