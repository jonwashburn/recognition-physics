import RecognitionPhysics.Physics.Gravity.MetricPaths

/-!
# Prescribing the exact affine volume change

In four dimensions, multiplying the inverse metric by a positive scalar
divides the volume density by its square. The correction below starts at
one with derivative zero. It changes the whole path without changing its
initial inverse-metric variation.
-/

namespace RecognitionPhysics.Physics.Gravity.AffineVolume

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise
open Filter MeasureTheory Set Metric TraceFreeTests TraceFreeStationarity MetricPaths

theorem scale_density (A : Mat4) {s : ℝ} (hs : 0 < s) :
    Real.sqrt |((s • A)⁻¹).det| = Real.sqrt |(A⁻¹).det| / s ^ 2 := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))).mp
  rw [Real.sq_sqrt (abs_nonneg _), div_pow, Real.sq_sqrt (abs_nonneg _),
    Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Ring.inverse_eq_inv,
    Matrix.det_smul, Fintype.card_fin, abs_inv, abs_inv, abs_mul, abs_pow, abs_of_pos hs]
  rw [mul_inv_rev, div_eq_mul_inv, ← pow_mul]

variable (g : SmoothMetric) (h : CompactSmoothVariation)

def target (t : ℝ) (x : Coord) :=
  g.vol x + t * (-(1 / 2 : ℝ) * g.vol x * pair (g.val x) (h.val x))

theorem target_zero (x : Coord) : target g h 0 x = g.vol x := by simp [target]

theorem target_fixed {x : Coord} (hx : x ∉ tsupport h.val) (t : ℝ) :
    target g h t x = g.vol x := by
  simp [target, image_eq_zero_of_notMem_tsupport hx, pair]

theorem target_smooth : ContDiff ℝ ∞ (fun p : Coord × ℝ => target g h p.2 p.1) := by
  have hv : ContDiff ℝ ∞ (fun p : Coord × ℝ => g.vol p.1) := g.vol_smooth.comp contDiff_fst
  have hp : ContDiff ℝ ∞ (fun x => pair (g.val x) (h.val x)) :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_matrix_apply g.smooth i j).mul (contDiff_matrix_apply h.smooth i j)
  exact hv.add (contDiff_snd.mul ((contDiff_const.mul hv).mul (hp.comp contDiff_fst)))

theorem target_deriv (x : Coord) : HasDerivAt (fun t => target g h t x)
    (-(1 / 2 : ℝ) * g.vol x * pair (g.val x) (h.val x)) 0 := by
  simpa only [one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const
    (-(1 / 2 : ℝ) * g.vol x * pair (g.val x) (h.val x))).const_add (g.vol x))

theorem target_positive :
    ∃ d > 0, ∀ t ∈ ball (0 : ℝ) d, ∀ x, 0 < target g h t x := by
  let U := {p : Coord × ℝ | 0 < target g h p.2 p.1}
  have hu : IsOpen U := isOpen_lt continuous_const (target_smooth g h).continuous
  have hk : tsupport h.val ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨x, t⟩ ⟨_, rfl : t = 0⟩
    change 0 < target g h 0 x
    rw [target_zero]
    exact g.vol_pos x
  obtain ⟨u, v, _, hv, hu0, hv0, huv⟩ :=
    generalized_tube_lemma h.compactSupport.isCompact isCompact_singleton hu hk
  obtain ⟨d, hd, hb⟩ := Metric.isOpen_iff.mp hv 0 (hv0 (mem_singleton _))
  refine ⟨d, hd, fun t ht x => ?_⟩
  by_cases hx : x ∈ tsupport h.val
  · exact huv (show (x,t) ∈ u ×ˢ v from ⟨hu0 hx, hb ht⟩)
  · rw [target_fixed g h hx]
    exact g.vol_pos x

def factor (t : ℝ) (x : Coord) :=
  Real.sqrt (density (line g h) t x / target g h t x)

theorem line_positive {t : ℝ} (ht : t ∈ ball (0 : ℝ) (line g h).radius) (x : Coord) :
    0 < density (line g h) t x :=
  Real.sqrt_pos.mpr (abs_pos.mpr (raw_nondeg _ ht x))

theorem factor_zero (x : Coord) : factor g h 0 x = 1 := by
  rw [factor, target_zero, density, raw_zero]
  change Real.sqrt (g.vol x / g.vol x) = 1
  rw [div_self (g.vol_ne_zero x), Real.sqrt_one]

theorem factor_fixed {x : Coord} (hx : x ∉ tsupport h.val) {t : ℝ}
    (ht : t ∈ ball (0 : ℝ) (line g h).radius) :
    factor g h t x = 1 := by
  rw [factor, target_fixed g h hx, density]
  rw [raw_outside (line g h) ht hx]
  change Real.sqrt (g.vol x / g.vol x) = 1
  rw [div_self (g.vol_ne_zero x), Real.sqrt_one]

theorem factor_deriv (x : Coord) : HasDerivAt (fun t => factor g h t x) 0 0 := by
  have ha := density_deriv (line g h) x
  rw [velocity_line] at ha
  have hb : density (line g h) 0 x = g.vol x := by rw [density, raw_zero]; rfl
  have hc := ha.div (target_deriv g h x) (by rw [target_zero]; exact g.vol_ne_zero x)
  have hd : HasDerivAt (fun t => density (line g h) t x / target g h t x) 0 0 := by
    apply hc.congr_deriv
    rw [target_zero, hb, mul_comm _ (g.vol x), sub_self, zero_div]
  apply (hd.sqrt (by rw [target_zero, hb, div_self (g.vol_ne_zero x)]; norm_num)).congr_deriv
  rw [zero_div]

/-- Realize the prescribed tangent and the entire affine density at once. -/
theorem realize :
    ∃ P : Family g, velocity P = h ∧ ∀ t ∈ ball (0 : ℝ) P.radius, ∀ x,
      density P t x = target g h t x := by
  obtain ⟨d, hd, htarget⟩ := target_positive g h
  let r := min (line g h).radius d
  have ha {t : ℝ} (ht : t ∈ ball (0 : ℝ) r) :
      t ∈ ball (0 : ℝ) (line g h).radius := ball_subset_ball (min_le_left _ _) ht
  have hb {t : ℝ} (ht : t ∈ ball (0 : ℝ) r) (x : Coord) : 0 < target g h t x :=
    htarget t (ball_subset_ball (min_le_right _ _) ht) x
  have hp {t : ℝ} (ht : t ∈ ball (0 : ℝ) r) (x : Coord) :
      0 < density (line g h) t x / target g h t x :=
    div_pos (line_positive g h (ha ht) x) (hb ht x)
  have hs {t : ℝ} (ht : t ∈ ball (0 : ℝ) r) (x : Coord) : 0 < factor g h t x :=
    Real.sqrt_pos.mpr (hp ht x)
  let P : Family g := {
    inv := fun t x => factor g h t x • (line g h).inv t x
    radius := r
    positive := lt_min (line g h).positive hd
    K := tsupport h.val
    compact := h.compactSupport.isCompact
    base := funext fun x => by rw [factor_zero, one_smul, (line g h).base]
    symm := fun t ht x => by rw [Matrix.transpose_smul, (line g h).symm t (ha ht)]
    nondeg := fun t ht x => by
      rw [Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (ne_of_gt (hs ht x))) ((line g h).nondeg t (ha ht) x)
    fixed := fun t ht x hx => by
      rw [factor_fixed g h hx (ha ht), one_smul, (line g h).fixed t (ha ht) x hx]
    smooth := by
      intro p hm
      have hf := ((density_smooth_at (line g h) p (ha hm.2)).div
        (target_smooth g h).contDiffAt (ne_of_gt (hb hm.2 p.1))).sqrt (ne_of_gt (hp hm.2 p.1))
      exact (hf.smul (inv_smooth_at (line g h) p (ha hm.2))).contDiffWithinAt }
  refine ⟨P, variation_eq (funext fun x => ?_), fun t ht x => ?_⟩
  · have hv := (factor_deriv g h x).smul (inv_deriv (line g h) x)
    rw [factor_zero, velocity_line, one_smul, zero_smul, add_zero] at hv
    exact (inv_deriv P x).unique hv
  · have he : P.inv t x = factor g h t x • (line g h).inv t x := rfl
    rw [density, raw, he, scale_density _ (hs ht x), factor, Real.sq_sqrt (hp ht x).le]
    have hn := ne_of_gt (line_positive g h (ha ht) x)
    exact div_div_cancel₀ hn

end
end RecognitionPhysics.Physics.Gravity.AffineVolume
