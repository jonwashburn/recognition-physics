import RecognitionPhysics.Derivation.Foundation.FiniteReportWindows

/-! Existence of finite certificates at every strict tolerance above the
uniform error bound. Compactness gives existence, with no asserted sample count. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

open Set Filter
open scoped Topology

def ceilingEstimate (g δ M ε x : ℝ) : ℝ :=
  (g * Jcost (x ^ 2) + ε + M) / 2 + δ - (g * Jcost x - ε)

theorem ceiling_le {F : ℝ → ℝ} {κ ε : ℝ} (hk : 0 < κ) (hr : Within F κ ε)
    (δ M : ℝ) {q : ℚ} (hq : 0 < (q : ℝ)) :
    localCeiling F δ M q - F q ≤ ceilingEstimate (2 / κ) δ M ε q := by
  have hh := (abs_le.mp (count_error hk hr q hq)).1
  have hs := (abs_le.mp (count_error hk hr (q ^ 2)
    (by rw [Rat.cast_pow]; positivity))).2
  rw [Rat.cast_pow] at hs
  unfold localCeiling ceilingEstimate
  linarith

theorem near_certificate {F : ℝ → ℝ} {κ ε δ ρ M η x : ℝ} (hk : 0 < κ)
    (hr : Within F κ ε) (hp : 0 < ρ) (hη : 0 < η) (hx : 0 < x) :
    ∃ w, Certified F (2 / κ) δ ρ M (ε + 2 * δ + η) w ∧ x ∈ Ioo w.lo w.hi := by
  let g := 2 / κ
  let D := ceilingEstimate g δ M ε
  obtain ⟨n, hn, hd⟩ := choose_depth (D x + 1) (half_pos hη)
  have hc : ContinuousAt D x := by
    unfold D ceilingEstimate Jcost
    fun_prop (disch := positivity)
  have hw : ContinuousAt (widthCoord g) x := by
    unfold widthCoord
    fun_prop (disch := positivity)
  have hl : ContinuousAt (logCoord n) x :=
    continuousAt_const.mul (continuousAt_const.mul (Real.continuousAt_log (ne_of_gt hx)))
  let s : Set ℝ := {y | 0 < y ∧ D y < D x + 1 ∧ |widthCoord g y - widthCoord g x| < η / 4 ∧
    |logCoord n y - logCoord n x| < ρ / 2}
  have hs : s ∈ 𝓝 x := by
    have he := hc.preimage_mem_nhds (isOpen_Iio.mem_nhds
      (show D x ∈ Iio (D x + 1) by simp))
    filter_upwards [Ioi_mem_nhds hx, he, Metric.tendsto_nhds.mp hw (η / 4) (by positivity),
      Metric.tendsto_nhds.mp hl (ρ / 2) (half_pos hp)] with y hy hy₁ hy₂ hy₃
    rw [Real.dist_eq] at hy₂ hy₃
    exact ⟨hy, hy₁, hy₂, hy₃⟩
  obtain ⟨a, b, ⟨ha, hb⟩, ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  obtain ⟨l, hl₀, hl₁⟩ := exists_between ha
  obtain ⟨u, hu₀, hu₁⟩ := exists_between hb
  obtain ⟨q, hq₀, hq₁⟩ := exists_rat_btwn (hl₁.trans hu₀)
  obtain ⟨hpos, _, hw₁, hm₁⟩ := ht ⟨hl₀, hl₁.trans hb⟩
  obtain ⟨_, _, hw₂, hm₂⟩ := ht ⟨ha.trans hu₀, hu₁⟩
  obtain ⟨hq, hq₂, _, _⟩ := ht ⟨hl₀.trans hq₀, hq₁.trans hu₁⟩
  refine ⟨⟨l, u, q, n⟩, ⟨hpos, ⟨hq₀.le, hq₁.le⟩, hn, ?_, ?_⟩, hl₁, hu₀⟩
  · dsimp only
    linarith [(abs_lt.mp hm₁).1, (abs_lt.mp hm₂).2]
  · have hv := div_le_div_of_nonneg_right
      ((ceiling_le hk hr δ M hq).trans hq₂.le) (sub_nonneg.mpr hn.le)
    change |F q - g * Jcost q| + 2 * δ +
      (localCeiling F δ M q - F q) / (2 ^ n - 1) + (widthCoord g u - widthCoord g l) ≤ _
    have hrq : |F q - g * Jcost q| ≤ ε := count_error hk hr q hq
    linarith [hv.trans hd.le, (abs_lt.mp hw₁).1, (abs_lt.mp hw₂).2]

theorem finite_certificates {F : ℝ → ℝ} {κ ε δ ρ M η : ℝ} (hk : 0 < κ)
    (hr : Within F κ ε) (hp : 0 < ρ) (hη : 0 < η) {s : Set ℝ}
    (hs : IsCompact s) (hp₀ : s ⊆ Ioi 0) :
    ∃ W : Finset Window, (∀ w ∈ W, Certified F (2 / κ) δ ρ M (ε + 2 * δ + η) w) ∧
      s ⊆ ⋃ w ∈ W, Icc w.lo w.hi := by
  classical
  let C := Certified F (2 / κ) δ ρ M (ε + 2 * δ + η)
  let U : Subtype C → Set ℝ := fun w => Ioo w.val.lo w.val.hi
  have hh : s ⊆ ⋃ w, U w := by
    intro x hx
    obtain ⟨w, hw, ht⟩ := near_certificate (δ := δ) (M := M) hk hr hp hη (hp₀ hx)
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, ht⟩
  obtain ⟨T, ht⟩ := hs.elim_finite_subcover U (fun _ => isOpen_Ioo) hh
  refine ⟨T.image Subtype.val, ?_, ?_⟩
  · intro w hw
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hw
    exact v.property
  · intro x hx
    obtain ⟨w, hw, hu⟩ := mem_iUnion₂.mp (ht hx)
    exact mem_iUnion₂.mpr ⟨w.val, Finset.mem_image_of_mem _ hw, ⟨hu.1.le, hu.2.le⟩⟩

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
