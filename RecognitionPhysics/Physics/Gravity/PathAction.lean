import RecognitionPhysics.Physics.Gravity.MetricContact

/-!
# Einstein-Hilbert variation along an arbitrary smooth local path

Both volume and action integrate a difference supported on a fixed compact set.
The individual densities need not be integrable on the whole chart.
-/

namespace RecognitionPhysics.Physics.Gravity.PathAction

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise
open Filter MeasureTheory Set Metric TraceFreeTests TraceFreeStationarity MetricPaths MetricContact

variable {g : SmoothMetric} (P : Family g)

def action (t : ℝ) : ℝ := ∫ x : Coord, ehDensityOf (raw P t) x - ehDensity g x

theorem partial_local (i : Fin 4) {f k : Coord → ℝ} {x : Coord} (he : f =ᶠ[𝓝 x] k) :
    partialDeriv i f x = partialDeriv i k x := by
  rw [partialDeriv, partialDeriv, he.fderiv_eq]

theorem density_local {M N : Coord → Mat4} {x : Coord} (he : M =ᶠ[𝓝 x] N) :
    ehDensityOf M x = ehDensityOf N x := by
  have hc {y : Coord} (h : M =ᶠ[𝓝 y] N) (ρ μ ν : Fin 4) :
      christoffelOf M y ρ μ ν = christoffelOf N y ρ μ ν := by
    have e (i j k : Fin 4) : partialDeriv i (fun z => M z j k) y =
        partialDeriv i (fun z => N z j k) y :=
      partial_local i (h.mono fun _ w => congrArg (fun A : Mat4 => A j k) w)
    simp only [christoffelOf, h.eq_of_nhds, e]
  have hd (i j k l : Fin 4) :
      partialDeriv i (fun y => christoffelOf M y j k l) x =
      partialDeriv i (fun y => christoffelOf N y j k l) x := by
    apply partial_local
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    exact hc hy j k l
  simp only [ehDensityOf, ricciScalarOf, ricciOf, riemannOf, he.eq_of_nhds, hc he, hd]

theorem outside {x : Coord} (hx : x ∉ P.K) {t : ℝ} (ht : t ∈ ball (0 : ℝ) P.radius) :
    ehDensityOf (raw P t) x = ehDensity g x := by
  unfold ehDensity
  apply density_local
  filter_upwards [P.compact.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact raw_outside P ht hy

theorem action_integral :
    HasDerivAt (action P) (∫ x : Coord, deriv (fun t => ehDensityOf (raw P t) x) 0) 0 := by
  have hs := (same_eh (P := P) (Q := P) (d := P.radius) ⟨P.positive, le_rfl, le_rfl, rfl⟩).left
  have hh : ContDiffOn ℝ ∞ (fun p : Coord × ℝ => ehDensityOf (raw P p.2) p.1 - ehDensity g p.1)
      (univ ×ˢ ball 0 P.radius) := hs.sub ((ehDensity_smooth g).comp contDiff_fst).contDiffOn
  refine (hasDerivAt_integral_of_smooth_compact_infty
    (F := fun x t => ehDensityOf (raw P t) x - ehDensity g x) P.positive P.compact hh
    (fun x hx _ ht => sub_eq_zero.mpr (outside P hx ht))).congr_deriv ?_
  apply integral_congr_ae
  filter_upwards with x
  exact ((slice_deriv P.positive hs x).sub_const (ehDensity g x)).deriv

theorem tangent_action (Q : Family g) (he : velocity P = velocity Q) :
    deriv (action P) 0 = deriv (action Q) 0 := by
  have h : Tangent (min P.radius Q.radius) P Q :=
    ⟨lt_min P.positive Q.positive, min_le_left _ _, min_le_right _ _, he⟩
  rw [(action_integral P).deriv, (action_integral Q).deriv]
  exact integral_congr_ae (Filter.Eventually.of_forall (same_eh h).speed)

theorem action_velocity :
    deriv (action P) 0 = deriv (actionDiff g (velocity P)) 0 :=
  tangent_action P (line g (velocity P)) (velocity_line g _).symm

theorem first_variation :
    HasDerivAt (action P) (∫ x : Coord, (∑ i, ∑ j, einstein g x i j *
      (velocity P).val x i j) * g.vol x) 0 := by
  rw [← (einstein_hilbert_first_variation g (velocity P)).deriv, ← action_velocity]
  exact (action_integral P).differentiableAt.hasDerivAt

theorem all_paths (m : SmoothMetric) :
    (∀ R : Family m, deriv (action R) 0 = 0) ↔ IsStationaryEH m :=
  ⟨fun h v => h (line m v), fun h R => (action_velocity R).trans (h _)⟩

theorem all_paths_iff (m : SmoothMetric) :
    (∀ R : Family m, deriv (action R) 0 = 0) ↔ ∀ x i j, ricci m x i j = 0 :=
  (all_paths m).trans (stationary_iff_ricci_zero m)

end
end RecognitionPhysics.Physics.Gravity.PathAction
