import RecognitionPhysics.Physics.Gravity.CosmologicalEquation

/-!
# Local paths of metrics on the whole chart

Each path specifies an inverse metric near parameter zero. The domain contains
a common open interval, and the change has one compact spatial support.
There are no assumptions on the values outside this parameter interval.
-/

namespace RecognitionPhysics.Physics.Gravity.MetricPaths

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise
open Filter MeasureTheory Set Metric TraceFreeTests TraceFreeStationarity

structure Family (g : SmoothMetric) where
  inv : ℝ → Coord → Mat4
  radius : ℝ
  positive : 0 < radius
  K : Set Coord
  compact : IsCompact K
  base : inv 0 = g.inv
  symm : ∀ t ∈ ball (0 : ℝ) radius, ∀ x, (inv t x).transpose = inv t x
  nondeg : ∀ t ∈ ball (0 : ℝ) radius, ∀ x, (inv t x).det ≠ 0
  fixed : ∀ t ∈ ball (0 : ℝ) radius, ∀ x ∉ K, inv t x = g.inv x
  smooth : ContDiffOn ℝ ∞ (fun p : Coord × ℝ => inv p.2 p.1) (univ ×ˢ ball 0 radius)

variable {g : SmoothMetric} (P : Family g)

def raw (t : ℝ) (x : Coord) : Mat4 := (P.inv t x)⁻¹

def density (t : ℝ) (x : Coord) := Real.sqrt |(raw P t x).det|

theorem raw_zero : raw P 0 = g.val := by
  funext x
  rw [raw, P.base, g.inv_inv]

theorem raw_outside {t : ℝ} (ht : t ∈ ball (0 : ℝ) P.radius) {x : Coord} (hx : x ∉ P.K) :
    raw P t x = g.val x := by
  rw [raw, P.fixed t ht x hx, g.inv_inv]

theorem raw_nondeg {t : ℝ} (ht : t ∈ ball (0 : ℝ) P.radius) (x : Coord) :
    (raw P t x).det ≠ 0 := by
  rw [raw, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero (P.nondeg t ht x)

theorem inv_smooth_at (p : Coord × ℝ) (ht : p.2 ∈ ball (0 : ℝ) P.radius) :
    ContDiffAt ℝ ∞ (fun q : Coord × ℝ => P.inv q.2 q.1) p :=
  P.smooth.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, ht⟩)

theorem raw_smooth_at (p : Coord × ℝ) (ht : p.2 ∈ ball (0 : ℝ) P.radius) :
    ContDiffAt ℝ ∞ (fun q : Coord × ℝ => raw P q.2 q.1) p :=
  contDiffAt_matrix_inv (inv_smooth_at P p ht) (P.nondeg _ ht _)

theorem density_smooth_at (p : Coord × ℝ) (ht : p.2 ∈ ball (0 : ℝ) P.radius) :
    ContDiffAt ℝ ∞ (fun q : Coord × ℝ => density P q.2 q.1) p :=
  contDiffAt_sqrt_abs_det (raw_smooth_at P p ht) (raw_nondeg P ht _)

/-- Every slice in the interval is an actual smooth metric. -/
def slice {t : ℝ} (ht : t ∈ ball (0 : ℝ) P.radius) : SmoothMetric where
  val := raw P t
  symm x := by rw [raw, Matrix.transpose_nonsing_inv, P.symm _ ht x]
  nondeg := raw_nondeg P ht
  smooth := contDiff_iff_contDiffAt.mpr fun x =>
    (raw_smooth_at P (x,t) ht).comp (f := fun y => (y,t)) x
      (show ContDiffAt ℝ ∞ (fun y => (y,t)) x from contDiffAt_id.prodMk contDiffAt_const)

theorem entry_smooth (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : Coord × ℝ => P.inv p.2 p.1 i j) (univ ×ˢ ball 0 P.radius) :=
  fun p hp => (contDiffAt_matrix_apply (inv_smooth_at P p hp.2) i j).contDiffWithinAt

/-- The tangent is extracted from the path, including its support and symmetry. -/
def velocity : CompactSmoothVariation where
  val x i j := deriv (fun t => P.inv t x i j) 0
  symm x := by
    ext i j
    have he : (fun t => P.inv t x j i) =ᶠ[𝓝 0] (fun t => P.inv t x i j) := by
      filter_upwards [ball_mem_nhds (0 : ℝ) P.positive] with t ht
      exact congrArg (fun M : Mat4 => M i j) (P.symm _ ht x)
    exact he.deriv_eq
  smooth := contDiff_of_matrix_apply fun i j =>
    contDiff_paramDeriv_zero_infty (F := fun x t => P.inv t x i j)
      P.positive (entry_smooth P i j)
  compactSupport := by
    apply HasCompactSupport.intro P.compact
    intro x hx
    ext i j
    have he : (fun t => P.inv t x i j) =ᶠ[𝓝 0] (fun _ => g.inv x i j) := by
      filter_upwards [ball_mem_nhds (0 : ℝ) P.positive] with t ht
      rw [P.fixed t ht x hx]
    exact he.deriv_eq.trans (deriv_const 0 _)

theorem inv_deriv (x : Coord) :
    HasDerivAt (fun t => P.inv t x) ((velocity P).val x) 0 := by
  apply hasDerivAt_of_matrix_apply
  intro i j
  have hs := (contDiffAt_matrix_apply
    (inv_smooth_at P (x,0) (mem_ball_self P.positive)) i j).comp (0 : ℝ)
      (show ContDiffAt ℝ ∞ (fun t => (x,t)) 0 from contDiffAt_const.prodMk contDiffAt_id)
  exact (hs.differentiableAt (by simp)).hasDerivAt

theorem raw_deriv (x : Coord) :
    HasDerivAt (fun t => raw P t x)
      (-g.val x * (velocity P).val x * g.val x) 0 := by
  have h := hasDerivAt_matrix_inv (P.nondeg _ (mem_ball_self P.positive) x) (inv_deriv P x)
  simpa only [P.base, g.inv_inv] using h

theorem density_deriv (x : Coord) :
    HasDerivAt (fun t => density P t x)
      (-(1 / 2 : ℝ) * g.vol x * pair (g.val x) ((velocity P).val x)) 0 := by
  refine (hasDerivAt_sqrt_abs_inv_det (P.nondeg _ (mem_ball_self P.positive) x)
    (inv_deriv P x)).congr_deriv ?_
  rw [P.base, g.inv_inv]
  have hs (i j : Fin 4) : (velocity P).val x j i = (velocity P).val x i j :=
    congrArg (fun M : Mat4 => M i j) ((velocity P).symm x)
  unfold SmoothMetric.vol pair
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [hs i j]

def volumeChange (t : ℝ) : ℝ := ∫ x : Coord, density P t x - g.vol x

theorem volume_deriv :
    HasDerivAt (volumeChange P) (-(1 / 2 : ℝ) * integratedTrace g (velocity P)) 0 := by
  have hs : ContDiffOn ℝ ∞ (fun p : Coord × ℝ => density P p.2 p.1 - g.vol p.1)
      (univ ×ˢ ball 0 P.radius) := fun p hp =>
    ((density_smooth_at P p hp.2).sub (g.vol_smooth.comp contDiff_fst).contDiffAt).contDiffWithinAt
  have hk : ∀ x ∉ P.K, ∀ t ∈ ball (0 : ℝ) P.radius, density P t x - g.vol x = 0 := by
    intro x hx t ht
    rw [density, raw_outside P ht hx, SmoothMetric.vol, sub_self]
  refine (hasDerivAt_integral_of_smooth_compact_infty
    (F := fun x t => density P t x - g.vol x) P.positive P.compact hs hk).congr_deriv ?_
  rw [integratedTrace, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [((density_deriv P x).sub_const (g.vol x)).deriv]
  ring

/-- The original inverse-linear test as a genuine local path. -/
def line (m : SmoothMetric) (h : CompactSmoothVariation) : Family m where
  inv := variedInv m h
  radius := (exists_pos_variedInv_nondeg m h).choose
  positive := (exists_pos_variedInv_nondeg m h).choose_spec.1
  K := tsupport h.val
  compact := h.compactSupport.isCompact
  base := funext (variedInv_zero m h)
  symm t _ x := by
    rw [variedInv, Matrix.transpose_add, Matrix.transpose_smul, m.inv_symm, h.symm]
  nondeg := (exists_pos_variedInv_nondeg m h).choose_spec.2
  fixed t _ _ hx := variedInv_outside m h t hx
  smooth := (variedInv_smooth m h).contDiffOn

theorem variation_eq {a b : CompactSmoothVariation} (he : a.val = b.val) : a = b := by
  cases a
  cases b
  simp_all

theorem velocity_line (m : SmoothMetric) (h : CompactSmoothVariation) :
    velocity (line m h) = h := by
  have hv : (velocity (line m h)).val = h.val :=
    funext fun x => (inv_deriv (line m h) x).unique (hasDerivAt_variedInv m h x)
  exact variation_eq hv

end
end RecognitionPhysics.Physics.Gravity.MetricPaths
