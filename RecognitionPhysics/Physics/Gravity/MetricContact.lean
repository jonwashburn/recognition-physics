import RecognitionPhysics.Physics.Gravity.MetricPaths

/-!
# Equal first variations survive spatial differentiation

Two smooth paths with the same velocity give the same first variation of
the Einstein-Hilbert density. The density uses second spatial derivatives,
so pointwise differentiability in the path parameter alone would not justify
the argument.
-/

namespace RecognitionPhysics.Physics.Gravity.MetricContact

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise
open Filter MeasureTheory Set Metric TraceFreeTests TraceFreeStationarity MetricPaths

structure Contact (d : ℝ) (F G : Coord → ℝ → ℝ) : Prop where
  left : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ ball 0 d)
  right : ContDiffOn ℝ ∞ (Function.uncurry G) (univ ×ˢ ball 0 d)
  value : ∀ x, F x 0 = G x 0
  speed : ∀ x, deriv (F x) 0 = deriv (G x) 0

variable {d : ℝ} {A B F G : Coord → ℝ → ℝ}

theorem slice_deriv (hd : 0 < d)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ ball 0 d)) (x : Coord) :
    HasDerivAt (F x) (deriv (F x) 0) 0 := by
  have hs : ContDiffAt ℝ ∞ (Function.uncurry F) (x,0) :=
    hf.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ x, mem_ball_self hd⟩)
  have ht := hs.comp (f := fun t : ℝ => (x,t)) 0
    (show ContDiffAt ℝ ∞ (fun t => (x,t)) 0 from contDiffAt_const.prodMk contDiffAt_id)
  exact (ht.differentiableAt (by simp)).hasDerivAt

theorem same_const (c : ℝ) : Contact d (fun _ _ => c) (fun _ _ => c) :=
  ⟨contDiffOn_const, contDiffOn_const, fun _ => rfl, fun _ => rfl⟩

theorem same_mul (hd : 0 < d) (h : Contact d A B) (k : Contact d F G) :
    Contact d (fun x t => A x t * F x t) (fun x t => B x t * G x t) := by
  refine ⟨h.left.mul k.left, h.right.mul k.right, fun x => by rw [h.value, k.value], ?_⟩
  intro x
  rw [((slice_deriv hd h.left x).fun_mul (slice_deriv hd k.left x)).deriv,
    ((slice_deriv hd h.right x).fun_mul (slice_deriv hd k.right x)).deriv,
    h.value, k.value, h.speed, k.speed]

theorem same_add (hd : 0 < d) (h : Contact d A B) (k : Contact d F G) :
    Contact d (fun x t => A x t + F x t) (fun x t => B x t + G x t) := by
  refine ⟨h.left.add k.left, h.right.add k.right, fun x => by rw [h.value, k.value], ?_⟩
  intro x
  rw [((slice_deriv hd h.left x).fun_add (slice_deriv hd k.left x)).deriv,
    ((slice_deriv hd h.right x).fun_add (slice_deriv hd k.right x)).deriv,
    h.speed, k.speed]

theorem same_sub (hd : 0 < d) (h : Contact d A B) (k : Contact d F G) :
    Contact d (fun x t => A x t - F x t) (fun x t => B x t - G x t) := by
  refine ⟨h.left.sub k.left, h.right.sub k.right, fun x => by rw [h.value, k.value], ?_⟩
  intro x
  rw [((slice_deriv hd h.left x).fun_sub (slice_deriv hd k.left x)).deriv,
    ((slice_deriv hd h.right x).fun_sub (slice_deriv hd k.right x)).deriv,
    h.speed, k.speed]

theorem same_sum (hd : 0 < d) {U V : Fin 4 → Coord → ℝ → ℝ}
    (h : ∀ i, Contact d (U i) (V i)) :
    Contact d (fun x t => ∑ i, U i x t) (fun x t => ∑ i, V i x t) := by
  refine ⟨ContDiffOn.sum fun i _ => (h i).left, ContDiffOn.sum fun i _ => (h i).right,
    fun x => Finset.sum_congr rfl fun i _ => (h i).value x, ?_⟩
  intro x
  have ha := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => slice_deriv hd (h i).left x)
  have hb := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => slice_deriv hd (h i).right x)
  rw [ha.deriv, hb.deriv]
  exact Finset.sum_congr rfl fun i _ => (h i).speed x

theorem same_partial (hd : 0 < d) (i : Fin 4) (h : Contact d F G) :
    Contact d (fun x t => partialDeriv i (fun y => F y t) x)
      (fun x t => partialDeriv i (fun y => G y t) x) := by
  refine ⟨contDiffOn_partialDeriv_param_infty i h.left,
    contDiffOn_partialDeriv_param_infty i h.right, ?_, ?_⟩
  · intro x
    rw [show (fun y => F y 0) = (fun y => G y 0) from funext h.value]
  · intro x
    rw [(hasDerivAt_partialDeriv_param_infty hd h.left x i).deriv,
      (hasDerivAt_partialDeriv_param_infty hd h.right x i).deriv,
      show (fun y => deriv (F y) 0) = (fun y => deriv (G y) 0) from funext h.speed]

variable {g : SmoothMetric} {P Q : Family g}

structure Tangent (d : ℝ) (P Q : Family g) : Prop where
  positive : 0 < d
  first : d ≤ P.radius
  second : d ≤ Q.radius
  equal : velocity P = velocity Q

theorem same_raw (h : Tangent d P Q) (i j : Fin 4) :
    Contact d (fun x t => raw P t x i j) (fun x t => raw Q t x i j) := by
  have hs (R : Family g) (hr : d ≤ R.radius) :
      ContDiffOn ℝ ∞ (fun p : Coord × ℝ => raw R p.2 p.1 i j) (univ ×ˢ ball 0 d) :=
    fun p hp => (contDiffAt_matrix_apply
      (raw_smooth_at R p (ball_subset_ball hr hp.2)) i j).contDiffWithinAt
  refine ⟨hs P h.first, hs Q h.second, fun x => by rw [raw_zero, raw_zero], ?_⟩
  intro x
  rw [(hasDerivAt_matrix_apply (raw_deriv P x) i j).deriv,
    (hasDerivAt_matrix_apply (raw_deriv Q x) i j).deriv, h.equal]

theorem same_inverse (h : Tangent d P Q) (i j : Fin 4) :
    Contact d (fun x t => (raw P t x)⁻¹ i j) (fun x t => (raw Q t x)⁻¹ i j) := by
  have hs (R : Family g) (hr : d ≤ R.radius) :
      ContDiffOn ℝ ∞ (fun p : Coord × ℝ => (raw R p.2 p.1)⁻¹ i j) (univ ×ˢ ball 0 d) :=
    fun p hp => (contDiffAt_matrix_apply (contDiffAt_matrix_inv
      (raw_smooth_at R p (ball_subset_ball hr hp.2))
      (raw_nondeg R (ball_subset_ball hr hp.2) _)) i j).contDiffWithinAt
  refine ⟨hs P h.first, hs Q h.second, fun x => by rw [raw_zero, raw_zero], ?_⟩
  intro x
  have aux (R : Family g) := hasDerivAt_matrix_apply
    (hasDerivAt_matrix_inv (raw_nondeg R (mem_ball_self R.positive) x) (raw_deriv R x)) i j
  rw [(aux P).deriv, (aux Q).deriv, raw_zero, raw_zero, h.equal]

theorem same_density (h : Tangent d P Q) :
    Contact d (fun x t => density P t x) (fun x t => density Q t x) := by
  refine ⟨fun p hp => (density_smooth_at P p (ball_subset_ball h.first hp.2)).contDiffWithinAt,
    fun p hp => (density_smooth_at Q p (ball_subset_ball h.second hp.2)).contDiffWithinAt,
    fun x => by rw [density, density, raw_zero, raw_zero], ?_⟩
  intro x
  rw [(density_deriv P x).deriv, (density_deriv Q x).deriv, h.equal]

theorem same_christoffel (h : Tangent d P Q) (ρ μ ν : Fin 4) :
    Contact d (fun x t => christoffelOf (raw P t) x ρ μ ν)
      (fun x t => christoffelOf (raw Q t) x ρ μ ν) := by
  have hd := h.positive
  have e (i j k) := same_partial hd i (same_raw h j k)
  exact same_mul hd (same_const (1 / 2)) (same_sum hd fun l =>
    same_mul hd (same_inverse h ρ l) (same_sub hd
      (same_add hd (e ν μ l) (e μ ν l)) (e l μ ν)))

theorem same_riemann (h : Tangent d P Q) (ρ σ μ ν : Fin 4) :
    Contact d (fun x t => riemannOf (raw P t) x ρ σ μ ν)
      (fun x t => riemannOf (raw Q t) x ρ σ μ ν) := by
  have hd := h.positive
  have c := same_christoffel h
  exact same_add hd
    (same_sub hd (same_partial hd μ (c ρ ν σ)) (same_partial hd ν (c ρ μ σ)))
    (same_sum hd fun l => same_sub hd (same_mul hd (c ρ μ l) (c l ν σ))
      (same_mul hd (c ρ ν l) (c l μ σ)))

theorem same_eh (h : Tangent d P Q) :
    Contact d (fun x t => ehDensityOf (raw P t) x)
      (fun x t => ehDensityOf (raw Q t) x) := by
  have hd := h.positive
  exact same_mul hd (same_sum hd fun μ => same_sum hd fun ν =>
    same_mul hd (same_inverse h μ ν) (same_sum hd fun ρ => same_riemann h ρ μ ρ ν))
    (same_density h)

end
end RecognitionPhysics.Physics.Gravity.MetricContact
