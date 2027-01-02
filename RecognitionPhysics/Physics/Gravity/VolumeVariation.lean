import RecognitionPhysics.Physics.Gravity.CosmologicalExample

namespace RecognitionPhysics.Physics.Gravity.VolumeVariation

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open TraceFreeTests TraceFreeStationarity MeasureTheory Set Metric

variable (g : SmoothMetric) (h : CompactSmoothVariation)

/-- The density difference has compact support even if the individual volumes are infinite. -/
def difference (x : Coord) (ε : ℝ) :=
  Real.sqrt |(variedMetricRaw g h ε x).det| - g.vol x

def volumeDiff (ε : ℝ) := ∫ x : Coord, difference g h x ε

theorem outside {x : Coord} (hx : x ∉ tsupport h.val) (ε : ℝ) :
    difference g h x ε = 0 := by
  rw [difference, variedMetricRaw_outside g h ε hx, SmoothMetric.vol, sub_self]

theorem smooth {δ : ℝ} (hd : ∀ ε ∈ ball (0 : ℝ) δ, ∀ x,
    (variedInv g h ε x).det ≠ 0) :
    ContDiffOn ℝ ∞ (Function.uncurry (difference g h)) (univ ×ˢ ball 0 δ) := by
  have hc := variedMetricRaw_smoothOn g h hd
  have ho : IsOpen ((univ : Set Coord) ×ˢ ball (0 : ℝ) δ) := isOpen_univ.prod isOpen_ball
  intro p hp
  have hs := contDiffAt_sqrt_abs_det (hc.contDiffAt (ho.mem_nhds hp))
    (variedMetricRaw_nondeg g h hd hp.2 p.1)
  exact (hs.sub ((g.vol_smooth.comp contDiff_fst).contDiffAt)).contDiffWithinAt

theorem integrable {δ : ℝ} (hd : ∀ ε ∈ ball (0 : ℝ) δ, ∀ x,
    (variedInv g h ε x).det ≠ 0) {ε : ℝ} (he : ε ∈ ball (0 : ℝ) δ) :
    Integrable (fun x => difference g h x ε) := by
  have hc := (smooth g h hd).comp_contDiff
    (contDiff_id.prodMk (contDiff_const (c := ε))) (fun x => ⟨mem_univ x, he⟩)
  exact hc.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.intro h.compactSupport.isCompact (fun _ hx => outside g h hx ε))

theorem derivative :
    HasDerivAt (volumeDiff g h) (-(1 / 2 : ℝ) * integratedTrace g h) 0 := by
  obtain ⟨δ, hδ, hd⟩ := exists_pos_variedInv_nondeg g h
  refine (hasDerivAt_integral_of_smooth_compact_infty (F := difference g h)
    hδ h.compactSupport.isCompact (smooth g h hd) (fun _ hx ε _ => outside g h hx ε)).congr_deriv ?_
  rw [integratedTrace, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : deriv (difference g h x) 0 = -(1 / 2 : ℝ) * g.vol x * pair (g.val x) (h.val x) :=
    ((hasDerivAt_variedVol g h x).sub_const (g.vol x)).deriv
  rw [he]
  ring

end

end RecognitionPhysics.Physics.Gravity.VolumeVariation
