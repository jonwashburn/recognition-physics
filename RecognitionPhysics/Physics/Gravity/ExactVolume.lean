import RecognitionPhysics.Physics.Gravity.AffineVolume
import RecognitionPhysics.Physics.Gravity.PathAction

/-!
# Exact volume constraints for Einstein-Hilbert stationarity

The pointwise and integrated constraints on paths differ for every metric.
They lead to the same critical metrics. All volume conditions concern
a neighborhood of zero and the integral of a difference.
-/

namespace RecognitionPhysics.Physics.Gravity.ExactVolume

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise
open Filter MeasureTheory Set Metric TraceFreeTests TraceFreeStationarity MetricPaths PathAction

variable {g : SmoothMetric} (P : Family g)

def Pointwise : Prop := ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x, density P t x = g.vol x

def Integrated : Prop := volumeChange P =ᶠ[𝓝 0] (fun _ => 0)

theorem integrable_differences {t : ℝ} (ht : t ∈ ball (0 : ℝ) P.radius) :
    Integrable (fun x => density P t x - g.vol x) ∧
    Integrable (fun x => ehDensityOf (raw P t) x - ehDensity g x) := by
  constructor
  · have hc : Continuous (fun x => density P t x - g.vol x) :=
      (slice P ht).vol_smooth.continuous.sub g.vol_smooth.continuous
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro P.compact
    intro x hx
    rw [density, raw_outside P ht hx, SmoothMetric.vol, sub_self]
  · have hc : Continuous (fun x => ehDensityOf (raw P t) x - ehDensity g x) :=
      (ehDensity_smooth (slice P ht)).continuous.sub (ehDensity_smooth g).continuous
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.intro P.compact
      (fun _ hx => sub_eq_zero.mpr (outside P hx ht)))

theorem implication (hp : Pointwise P) : Integrated P := by
  filter_upwards [hp] with t ht
  simp [volumeChange, ht]

theorem trace_zero (hp : Pointwise P) : TraceFree g (velocity P) := by
  intro x
  have he : (fun t => density P t x) =ᶠ[𝓝 0] (fun _ => g.vol x) :=
    hp.mono fun _ ht => ht x
  have hz := he.deriv_eq
  rw [(density_deriv P x).deriv, deriv_const] at hz
  exact (mul_eq_zero.mp hz).resolve_left
    (mul_ne_zero (by norm_num) (g.vol_ne_zero x))

theorem integrated_zero (hp : Integrated P) : integratedTrace g (velocity P) = 0 := by
  have he := Filter.EventuallyEq.deriv_eq hp
  rw [(volume_deriv P).deriv, deriv_const] at he
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

variable (m : SmoothMetric) (h : CompactSmoothVariation)

theorem pointwise_tangent :
    TraceFree m h ↔ ∃ R : Family m, velocity R = h ∧ Pointwise R := by
  constructor
  · intro ht
    obtain ⟨R, hr, he⟩ := AffineVolume.realize m h
    refine ⟨R, hr, ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℝ) R.positive] with t hb
    intro x
    simp [he t hb x, AffineVolume.target, ht x]
  · rintro ⟨R, rfl, hp⟩
    exact trace_zero R hp

theorem integrated_tangent :
    integratedTrace m h = 0 ↔ ∃ R : Family m, velocity R = h ∧ Integrated R := by
  constructor
  · intro ht
    obtain ⟨R, hr, he⟩ := AffineVolume.realize m h
    refine ⟨R, hr, ?_⟩
    filter_upwards [ball_mem_nhds (0 : ℝ) R.positive] with t hb
    calc
      volumeChange R t = (t * -(1 / 2 : ℝ)) * integratedTrace m h := by
        rw [volumeChange, integratedTrace, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with x
        rw [he t hb, AffineVolume.target]
        ring
      _ = 0 := by rw [ht, mul_zero]
  · rintro ⟨R, rfl, hp⟩
    exact integrated_zero R hp

def Critical (C : Family m → Prop) : Prop :=
  ∀ R : Family m, C R → deriv (action R) 0 = 0

theorem pointwise_iff : Critical m Pointwise ↔ Stationary m := by
  constructor
  · intro hs v hv
    obtain ⟨R, rfl, hr⟩ := (pointwise_tangent m v).mp hv
    rw [← action_velocity, hs R hr]
  · intro hs R hr
    rw [action_velocity, hs _ (trace_zero R hr)]

theorem integrated_iff : Critical m Integrated ↔ Stationary m := by
  rw [VolumeDirection.global_trace_iff]
  constructor
  · intro hs v hv
    obtain ⟨R, rfl, hr⟩ := (integrated_tangent m v).mp hv
    rw [← action_velocity, hs R hr]
  · intro hs R hr
    rw [action_velocity, hs _ (integrated_zero R hr)]

theorem exact_iff :
    (Critical m Pointwise ↔ Critical m Integrated) ∧
    (Critical m Integrated ↔ ∃! c : ℝ, ∀ x i j, ricci m x i j = c * m.val x i j) :=
  ⟨(pointwise_iff m).trans (integrated_iff m).symm, (integrated_iff m).trans (stationary_iff m)⟩

/-- The exact constraint still permits nonzero cosmological constants. -/
theorem strict_example (q : ℝ) (hq : q ≠ 0) :
    Critical (ExponentialMetric.metric q hq) Integrated ∧
    ¬ (∀ R : Family (ExponentialMetric.metric q hq), deriv (action R) 0 = 0) := by
  rw [integrated_iff, all_paths]
  exact CosmologicalExample.strict_example q hq

/-- Every chart admits a path that redistributes volume with exactly zero net change. -/
theorem different_constraints :
    ∃ R : Family m, Integrated R ∧ ¬ Pointwise R := by
  obtain ⟨v, hv⟩ := VolumeDirection.exists_test m
  obtain ⟨x, hx⟩ : ∃ x, x ∉ tsupport v.val := by
    by_contra! hc
    exact v.compactSupport.isCompact.ne_univ (Set.eq_univ_of_forall hc)
  obtain ⟨φ, hs, hk, _, hp, _⟩ :=
    exists_smooth_compact_bump x (show (0 : ℝ) < 1 by norm_num)
  let u := VolumeDirection.scaleTest m φ hs hk
  let c := integratedTrace m u / integratedTrace m v
  let w : CompactSmoothVariation := {
    val := fun y => u.val y - c • v.val y
    symm := fun y => by rw [Matrix.transpose_sub, Matrix.transpose_smul, u.symm, v.symm]
    smooth := u.smooth.sub (contDiff_const.smul v.smooth)
    compactSupport := by
      apply HasCompactSupport.intro (u.compactSupport.isCompact.union v.compactSupport.isCompact)
      intro y hy
      obtain ⟨ha,hb⟩ := not_or.mp hy
      rw [image_eq_zero_of_notMem_tsupport ha, image_eq_zero_of_notMem_tsupport hb,
        smul_zero, sub_zero] }
  have hi (a : CompactSmoothVariation) :
      Integrable (fun y => pair (m.val y) (a.val y) * m.vol y) := by
    have hpair : ContDiff ℝ ∞ (fun y => pair (m.val y) (a.val y)) :=
      ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
        (contDiff_matrix_apply m.smooth i j).mul (contDiff_matrix_apply a.smooth i j)
    apply (hpair.mul m.vol_smooth).continuous.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro a.compactSupport.isCompact
    intro y hy
    simp [image_eq_zero_of_notMem_tsupport hy, pair]
  have hw : integratedTrace m w = 0 := by
    have e (y : Coord) : pair (m.val y) (w.val y) =
        pair (m.val y) (u.val y) - c * pair (m.val y) (v.val y) := by
      rw [← pair_smul]
      simp only [w, pair, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
    calc
      integratedTrace m w = integratedTrace m u - c * integratedTrace m v := by
        rw [integratedTrace, integratedTrace, integratedTrace, ← integral_const_mul,
          ← integral_sub (hi u) ((hi v).const_mul c)]
        apply integral_congr_ae
        filter_upwards with y
        rw [e y]
        ring
      _ = 0 := by rw [show c * integratedTrace m v = integratedTrace m u from
          div_mul_cancel₀ _ hv, sub_self]
  obtain ⟨R, hr, hnet⟩ := (integrated_tangent m w).mp hw
  refine ⟨R, hnet, fun hpt => ?_⟩
  have he := trace_zero R hpt x
  rw [hr] at he
  change pair (m.val x) (φ x • m.inv x - c • v.val x) = 0 at he
  rw [image_eq_zero_of_notMem_tsupport hx, smul_zero, sub_zero, pair_smul, metric_pair] at he
  exact (mul_ne_zero (ne_of_gt hp) (by norm_num)) he

/-- On any path through an Einstein metric, even one changing the volume,
the two first variations are proportional. -/
theorem proportional {c : ℝ} (he : ∀ x i j, ricci g x i j = c * g.val x i j) :
    deriv (action P) 0 = 2 * c * deriv (volumeChange P) 0 := by
  rw [action_velocity, action_of_constant g (c := c) he, (volume_deriv P).deriv]
  ring

theorem transverse : ∃ R : Family m, deriv (volumeChange R) 0 ≠ 0 := by
  obtain ⟨v, hv⟩ := VolumeDirection.exists_test m
  refine ⟨line m v, ?_⟩
  rw [(volume_deriv _).deriv, velocity_line]
  exact mul_ne_zero (by norm_num) hv

/-- One transverse path reads the cosmological constant, conditional on
stationarity under the exact net-volume constraint. -/
theorem read_constant (hs : Critical g Integrated) (hp : deriv (volumeChange P) 0 ≠ 0)
    (c : ℝ) : CosmologicalEquation.StationaryAt g c ↔
      c = deriv (action P) 0 / (2 * deriv (volumeChange P) 0) := by
  obtain ⟨r, hr, _⟩ := (exact_iff g).2.mp hs
  have hm := (CosmologicalEquation.unique_shift g).mp ((integrated_iff g).mp hs)
  have hstat := (CosmologicalEquation.ricci_iff g r).mpr hr
  have he : deriv (action P) 0 / (2 * deriv (volumeChange P) 0) = r := by
    rw [div_eq_iff (mul_ne_zero (by norm_num) hp), proportional P hr]
    ring
  rw [he]
  exact ⟨fun hc => hm.unique hc hstat, fun hc => hc.symm ▸ hstat⟩

end
end RecognitionPhysics.Physics.Gravity.ExactVolume
