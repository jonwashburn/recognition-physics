import RecognitionPhysics.Derivation.Foundation.DyadicReportBound

/-! A cap and midpoint control give a local comparison to every nearby report.
Continuous comparison functions can therefore be extended from count ratios. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

open Set Filter
open scoped Topology

theorem choose_depth (D : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ, 1 < (2 : ℝ) ^ n ∧ D / (2 ^ n - 1) < η := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (D / η + 1))
  have hp : (n : ℝ) < 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n))
  obtain ⟨hl, hu⟩ := max_lt_iff.mp (hn.trans hp)
  refine ⟨n, hl, ?_⟩
  rw [div_lt_iff₀ (sub_pos.mpr hl), mul_comm, ← div_lt_iff₀ hη]
  linarith

theorem oscillation {F : ℝ → ℝ} {δ : ℝ} (hm : Midpoint F δ) (hb : BoundedAtBalance F)
    {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    ∀ᶠ y in 𝓝 x, 0 < y ∧ |F y - F x| < 2 * δ + η := by
  obtain ⟨ρ, M, hc⟩ := hb
  obtain ⟨n, hn, hd⟩ := choose_depth (localCeiling F δ M x - F x) hη
  have hcst : ContinuousAt (fun y => 2 * ((2 : ℝ) ^ n * |Real.log y - Real.log x|)) x := by
    exact continuousAt_const.mul (continuousAt_const.mul
      ((Real.continuousAt_log (ne_of_gt hx)).sub continuousAt_const).abs)
  have ht := hcst.preimage_mem_nhds (isOpen_Iio.mem_nhds
    (show 2 * ((2 : ℝ) ^ n * |Real.log x - Real.log x|) ∈ Iio ρ by simpa using hc.1))
  filter_upwards [Ioi_mem_nhds hx, ht] with y hy hdist
  exact ⟨hy, (local_deviation hm hc hx hy hn (le_of_lt hdist)).trans_lt
    (by linarith)⟩

theorem continuous_midpoints {F : ℝ → ℝ} (hm : Midpoint F 0) (hb : BoundedAtBalance F)
    {x : ℝ} (hx : 0 < x) : ContinuousAt F x := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [oscillation hm hb hx hη] with y hy
  simpa only [Real.dist_eq, mul_zero, zero_add] using hy.2

theorem count_near {x : ℝ} (hx : 0 < x) {p : ℝ → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ q : ℚ, 0 < (q : ℝ) ∧ p q := by
  obtain ⟨l, u, ⟨hl, hu⟩, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨q, hq, ht⟩ := exists_rat_btwn hu
  exact ⟨q, hx.trans hq, hs ⟨hl.trans hq, ht⟩⟩

theorem extend_envelope {F L U : ℝ → ℝ} {δ x : ℝ} (hm : Midpoint F δ)
    (hb : BoundedAtBalance F) (hx : 0 < x) (hl : ContinuousAt L x) (hu : ContinuousAt U x)
    (hr : ∀ q : ℚ, 0 < (q : ℝ) → L q ≤ F q ∧ F q ≤ U q) :
    L x - 2 * δ ≤ F x ∧ F x ≤ U x + 2 * δ := by
  have near {η : ℝ} (hη : 0 < η) :
      ∃ q : ℚ, 0 < (q : ℝ) ∧ |F q - F x| < 2 * δ + η ∧
        |L q - L x| < η ∧ |U q - U x| < η := by
    apply count_near hx (p := fun y => |F y - F x| < 2 * δ + η ∧
      |L y - L x| < η ∧ |U y - U x| < η)
    filter_upwards [oscillation hm hb hx hη, Metric.tendsto_nhds.mp hl η hη,
      Metric.tendsto_nhds.mp hu η hη] with y hy h₁ h₂
    rw [Real.dist_eq] at h₁ h₂
    exact ⟨hy.2, h₁, h₂⟩
  constructor
  · by_contra! hd
    obtain ⟨q, hq, hf, ha, _⟩ := near (show 0 < (L x - 2 * δ - F x) / 2 by linarith)
    linarith [(abs_lt.mp hf).2, (abs_lt.mp ha).1, (hr q hq).1]
  · by_contra! hd
    obtain ⟨q, hq, hf, _, ha⟩ := near (show 0 < (F x - U x - 2 * δ) / 2 by linarith)
    linarith [(abs_lt.mp hf).1, (abs_lt.mp ha).2, (hr q hq).2]

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
