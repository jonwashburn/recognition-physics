import RecognitionPhysics.Physics.Gravity.Geometry

/-!
# Compactly supported variations of the inverse metric

Compactness gives a single interval of nondegeneracy for all spatial points.
The connection and curvature vary smoothly on that interval. Locality also
gives a fixed compact support for the density difference and the boundary term.
-/

open Filter Set Metric
open scoped ContDiff Topology Matrix.Norms.Elementwise

namespace RecognitionPhysics.Physics.Gravity

noncomputable section

structure CompactSmoothVariation where
  val : Coord → Mat4
  symm : ∀ x, (val x).transpose = val x
  smooth : ContDiff ℝ ∞ val
  compactSupport : HasCompactSupport val

variable (g : SmoothMetric) (h : CompactSmoothVariation)

def variedInv (ε : ℝ) (x : Coord) : Mat4 := g.inv x + ε • h.val x

def variedMetricRaw (ε : ℝ) (x : Coord) : Mat4 := (variedInv g h ε x)⁻¹

theorem variedInv_zero (x : Coord) : variedInv g h 0 x = g.inv x := by simp [variedInv]

theorem variedMetricRaw_zero : variedMetricRaw g h 0 = g.val := by
  funext x
  rw [variedMetricRaw, variedInv_zero, g.inv_inv]

theorem variedMetricRaw_symm (ε : ℝ) (x : Coord) :
    (variedMetricRaw g h ε x).transpose = variedMetricRaw g h ε x := by
  rw [variedMetricRaw, Matrix.transpose_nonsing_inv, variedInv, Matrix.transpose_add,
    Matrix.transpose_smul, g.inv_symm, h.symm]

theorem variedInv_outside (ε : ℝ) {x : Coord} (hx : x ∉ tsupport h.val) :
    variedInv g h ε x = g.inv x := by
  simp [variedInv, image_eq_zero_of_notMem_tsupport hx]

theorem variedMetricRaw_outside (ε : ℝ) {x : Coord} (hx : x ∉ tsupport h.val) :
    variedMetricRaw g h ε x = g.val x := by
  rw [variedMetricRaw, variedInv_outside g h ε hx, g.inv_inv]

theorem variedInv_smooth :
    ContDiff ℝ ∞ (fun p : Coord × ℝ => variedInv g h p.2 p.1) :=
  (g.inv_smooth.comp contDiff_fst).add (contDiff_snd.smul (h.smooth.comp contDiff_fst))

theorem exists_pos_variedInv_nondeg :
    ∃ δ > 0, ∀ ε ∈ ball (0 : ℝ) δ, ∀ x, (variedInv g h ε x).det ≠ 0 := by
  let S := {p : Coord × ℝ | (variedInv g h p.2 p.1).det ≠ 0}
  have hs : IsOpen S := isOpen_ne_fun (contDiff_det (variedInv_smooth g h)).continuous
    continuous_const
  have hi : tsupport h.val ×ˢ ({0} : Set ℝ) ⊆ S := by
    rintro ⟨x, ε⟩ ⟨_, rfl : ε = 0⟩
    change (variedInv g h 0 x).det ≠ 0
    rw [variedInv_zero]
    exact g.inv_det_ne_zero x
  obtain ⟨u, v, _, hv, hu, hv0, huv⟩ :=
    generalized_tube_lemma h.compactSupport.isCompact isCompact_singleton hs hi
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hv 0 (hv0 (mem_singleton _))
  refine ⟨δ, hδ, fun ε he x => ?_⟩
  by_cases hx : x ∈ tsupport h.val
  · have ht := huv (show (x, ε) ∈ u ×ˢ v from ⟨hu hx, hb he⟩)
    change (variedInv g h ε x).det ≠ 0 at ht
    exact ht
  · rw [variedInv_outside g h ε hx]
    exact g.inv_det_ne_zero x

/-! Local equality propagates through every spatial derivative. -/

theorem variedMetricRaw_eventuallyEq (ε : ℝ) {x : Coord} (hx : x ∉ tsupport h.val) :
    variedMetricRaw g h ε =ᶠ[𝓝 x] g.val := by
  filter_upwards [(isClosed_tsupport h.val).isOpen_compl.mem_nhds hx] with y hy
  exact variedMetricRaw_outside g h ε hy

private theorem partial_congr {f f' : Coord → ℝ} {x : Coord} (i : Fin 4)
    (he : f =ᶠ[𝓝 x] f') : partialDeriv i f x = partialDeriv i f' x := by
  rw [partialDeriv, partialDeriv, he.fderiv_eq]

private theorem christoffel_outside (ε : ℝ) {x : Coord} (hx : x ∉ tsupport h.val)
    (ρ μ ν : Fin 4) : christoffelOf (variedMetricRaw g h ε) x ρ μ ν = christoffel g x ρ μ ν := by
  have d (i j k : Fin 4) : partialDeriv i (fun y => variedMetricRaw g h ε y j k) x =
      partialDeriv i (fun y => g.val y j k) x :=
    partial_congr i ((variedMetricRaw_eventuallyEq g h ε hx).mono fun _ e =>
      congrArg (fun A : Mat4 => A j k) e)
  simp only [christoffel, christoffelOf, variedMetricRaw_outside g h ε hx, d]

theorem christoffel_eventuallyEq (ε : ℝ) {x : Coord} (hx : x ∉ tsupport h.val)
    (ρ μ ν : Fin 4) : (fun y => christoffelOf (variedMetricRaw g h ε) y ρ μ ν) =ᶠ[𝓝 x]
      fun y => christoffel g y ρ μ ν := by
  filter_upwards [(isClosed_tsupport h.val).isOpen_compl.mem_nhds hx] with y hy
  exact christoffel_outside g h ε hy ρ μ ν

private theorem ricci_outside (ε : ℝ) {x : Coord} (hx : x ∉ tsupport h.val)
    (μ ν : Fin 4) : ricciOf (variedMetricRaw g h ε) x μ ν = ricci g x μ ν := by
  have d (i j k l) := partial_congr i (christoffel_eventuallyEq g h ε hx j k l)
  simp only [ricci, ricciOf, riemannOf, d, christoffel_outside g h ε hx, christoffel]

theorem ricci_eventuallyEq (ε : ℝ) {x : Coord} (hx : x ∉ tsupport h.val) (μ ν : Fin 4) :
    (fun y => ricciOf (variedMetricRaw g h ε) y μ ν) =ᶠ[𝓝 x] fun y => ricci g y μ ν := by
  filter_upwards [(isClosed_tsupport h.val).isOpen_compl.mem_nhds hx] with y hy
  exact ricci_outside g h ε hy μ ν

theorem ehDensity_outside (ε : ℝ) {x : Coord} (hx : x ∉ tsupport h.val) :
    ehDensityOf (variedMetricRaw g h ε) x = ehDensity g x := by
  simp only [ehDensity, ehDensityOf, ricciScalarOf, variedMetricRaw_outside g h ε hx,
    ricci_outside g h ε hx, ricci]

theorem ehDensity_eventuallyEq (ε : ℝ) {x : Coord} (hx : x ∉ tsupport h.val) :
    ehDensityOf (variedMetricRaw g h ε) =ᶠ[𝓝 x] ehDensity g := by
  filter_upwards [(isClosed_tsupport h.val).isOpen_compl.mem_nhds hx] with y hy
  exact ehDensity_outside g h ε hy

section JointSmoothness

variable {δ : ℝ} (hd : ∀ ε ∈ ball (0 : ℝ) δ, ∀ x, (variedInv g h ε x).det ≠ 0)

include hd

theorem variedMetricRaw_nondeg {ε : ℝ} (hε : ε ∈ ball (0 : ℝ) δ) (x : Coord) :
    (variedMetricRaw g h ε x).det ≠ 0 := by
  rw [variedMetricRaw, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  exact inv_ne_zero (hd ε hε x)

private theorem rawSmoothAt (p : Coord × ℝ) (hp : p.2 ∈ ball (0 : ℝ) δ) :
    ContDiffAt ℝ ∞ (fun q : Coord × ℝ => variedMetricRaw g h q.2 q.1) p :=
  contDiffAt_matrix_inv (variedInv_smooth g h).contDiffAt (hd _ hp _)

theorem variedMetricRaw_smoothOn :
    ContDiffOn ℝ ∞ (fun p : Coord × ℝ => variedMetricRaw g h p.2 p.1) (univ ×ˢ ball 0 δ) :=
  fun p hp => (rawSmoothAt g h hd p hp.2).contDiffWithinAt

private theorem invEntry_smoothOn (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : Coord × ℝ => (variedMetricRaw g h p.2 p.1)⁻¹ i j)
      (univ ×ˢ ball 0 δ) :=
  fun p hp => (contDiffAt_matrix_apply (contDiffAt_matrix_inv (rawSmoothAt g h hd p hp.2)
    (variedMetricRaw_nondeg g h hd hp.2 p.1)) i j).contDiffWithinAt

theorem christoffel_smoothOn (ρ μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : Coord × ℝ => christoffelOf (variedMetricRaw g h p.2) p.1 ρ μ ν)
      (univ ×ˢ ball 0 δ) := by
  have d (i j k : Fin 4) := contDiffOn_partialDeriv_param_infty
    (F := fun y t => variedMetricRaw g h t y j k) (δ := δ) i
    (fun p hp => (contDiffAt_matrix_apply (rawSmoothAt g h hd p hp.2) j k).contDiffWithinAt)
  unfold christoffelOf
  refine contDiffOn_const.mul (ContDiffOn.sum fun l _ => ?_)
  exact (invEntry_smoothOn g h hd ρ l).mul (((d ν μ l).add (d μ ν l)).sub (d l μ ν))

theorem ricci_smoothOn (μ ν : Fin 4) :
    ContDiffOn ℝ ∞ (fun p : Coord × ℝ => ricciOf (variedMetricRaw g h p.2) p.1 μ ν)
      (univ ×ˢ ball 0 δ) := by
  have c := christoffel_smoothOn g h hd
  have d (i j k l : Fin 4) := contDiffOn_partialDeriv_param_infty
    (F := fun y t => christoffelOf (variedMetricRaw g h t) y j k l) i (c j k l)
  unfold ricciOf riemannOf
  refine ContDiffOn.sum fun ρ _ => ((d ρ ρ ν μ).sub (d ν ρ ρ μ)).add
    (ContDiffOn.sum fun l _ => ?_)
  exact ((c ρ ρ l).mul (c l ν μ)).sub ((c ρ ν l).mul (c l ρ μ))

theorem ehDensity_smoothOn :
    ContDiffOn ℝ ∞ (fun p : Coord × ℝ => ehDensityOf (variedMetricRaw g h p.2) p.1)
      (univ ×ˢ ball 0 δ) := by
  unfold ehDensityOf ricciScalarOf
  refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (invEntry_smoothOn g h hd i j).mul (ricci_smoothOn g h hd i j)).mul ?_
  exact fun p hp => (contDiffAt_sqrt_abs_det (rawSmoothAt g h hd p hp.2)
    (variedMetricRaw_nondeg g h hd hp.2 p.1)).contDiffWithinAt

end JointSmoothness

/-! ## The variation of the connection and Ricci tensor -/

def deltaGamma (x : Coord) (ρ μ ν : Fin 4) : ℝ :=
  deriv (fun ε => christoffelOf (variedMetricRaw g h ε) x ρ μ ν) 0

theorem deltaGamma_smooth (ρ μ ν : Fin 4) :
    ContDiff ℝ ∞ (fun x => deltaGamma g h x ρ μ ν) := by
  obtain ⟨δ, hδ, hd⟩ := exists_pos_variedInv_nondeg g h
  exact contDiff_paramDeriv_zero_infty
    (F := fun y t => christoffelOf (variedMetricRaw g h t) y ρ μ ν) hδ
    (christoffel_smoothOn g h hd ρ μ ν)

theorem deltaGamma_outside {x : Coord} (hx : x ∉ tsupport h.val) (ρ μ ν : Fin 4) :
    deltaGamma g h x ρ μ ν = 0 := by
  simp [deltaGamma, christoffel_outside g h _ hx]

theorem deltaGamma_compactSupport (ρ μ ν : Fin 4) :
    HasCompactSupport (fun x => deltaGamma g h x ρ μ ν) :=
  HasCompactSupport.intro h.compactSupport.isCompact fun _ hx =>
    deltaGamma_outside g h hx ρ μ ν

theorem deltaGamma_symm (x : Coord) (ρ μ ν : Fin 4) :
    deltaGamma g h x ρ μ ν = deltaGamma g h x ρ ν μ := by
  have hs (ε : ℝ) (y : Coord) : variedMetricRaw g h ε y μ ν = variedMetricRaw g h ε y ν μ :=
    congrArg (fun M : Mat4 => M ν μ) (variedMetricRaw_symm g h ε y)
  unfold deltaGamma
  congr 1
  funext ε
  unfold christoffelOf
  rw [funext (hs ε)]
  simp only [add_comm]

theorem hasDerivAt_christoffel (x : Coord) (ρ μ ν : Fin 4) :
    HasDerivAt (fun ε => christoffelOf (variedMetricRaw g h ε) x ρ μ ν)
      (deltaGamma g h x ρ μ ν) 0 := by
  obtain ⟨δ, hδ, hd⟩ := exists_pos_variedInv_nondeg g h
  have hc := (christoffel_smoothOn g h hd ρ μ ν).contDiffAt
    ((isOpen_univ.prod isOpen_ball).mem_nhds
      (show (x, (0 : ℝ)) ∈ univ ×ˢ ball 0 δ from ⟨mem_univ x, mem_ball_self hδ⟩))
  exact ((hc.differentiableAt (by simp)).comp 0
    (hasFDerivAt_prodMk_right x (0 : ℝ)).differentiableAt).hasDerivAt

def covDerivDeltaGamma (x : Coord) (σ ρ μ ν : Fin 4) : ℝ :=
  partialDeriv σ (fun y => deltaGamma g h y ρ μ ν) x +
    ∑ l, christoffel g x ρ σ l * deltaGamma g h x l μ ν -
    ∑ l, christoffel g x l σ μ * deltaGamma g h x ρ l ν -
    ∑ l, christoffel g x l σ ν * deltaGamma g h x ρ μ l

private theorem connection_product_rule (x : Coord) (i μ ν : Fin 4) :
    HasDerivAt (fun ε => riemannOf (variedMetricRaw g h ε) x i μ i ν)
      (covDerivDeltaGamma g h x i i μ ν - covDerivDeltaGamma g h x ν i i μ) 0 := by
  obtain ⟨δ, hδ, hd⟩ := exists_pos_variedInv_nondeg g h
  have d (a b c k : Fin 4) :
      HasDerivAt (fun ε => partialDeriv a
        (fun y => christoffelOf (variedMetricRaw g h ε) y b c k) x)
        (partialDeriv a (fun y => deltaGamma g h y b c k) x) 0 :=
    hasDerivAt_partialDeriv_param_infty
      (F := fun y ε => christoffelOf (variedMetricRaw g h ε) y b c k)
      hδ (christoffel_smoothOn g h hd b c k) x a
  have c := hasDerivAt_christoffel g h x
  have q (l : Fin 4) := ((c i i l).mul (c l ν μ)).sub ((c i ν l).mul (c l i μ))
  have dq := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ => q l)
  refine (((d i i ν μ).sub (d ν i i μ)).add dq).congr_deriv ?_
  have c0 (a b k) : christoffelOf (variedMetricRaw g h 0) x a b k = christoffel g x a b k := by
    rw [variedMetricRaw_zero]; rfl
  simp only [covDerivDeltaGamma, c0, deltaGamma_symm g h _ i ν μ,
    christoffel_symm g x _ ν μ, deltaGamma_symm g h x _ ν μ]
  have cancel : ∑ l, christoffel g x l i ν * deltaGamma g h x i μ l =
      ∑ l, christoffel g x l ν i * deltaGamma g h x i l μ :=
    Finset.sum_congr rfl fun l _ => by
      rw [christoffel_symm g x l i ν, deltaGamma_symm g h x i μ l]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, cancel,
    mul_comm (deltaGamma g h x _ _ _), deltaGamma_symm g h x i ν _]
  ring

theorem palatini_identity (x : Coord) (μ ν : Fin 4) :
    HasDerivAt (fun ε => ricciOf (variedMetricRaw g h ε) x μ ν)
      ((∑ ρ, covDerivDeltaGamma g h x ρ ρ μ ν) -
       ∑ ρ, covDerivDeltaGamma g h x ν ρ ρ μ) 0 := by
  rw [← Finset.sum_sub_distrib]
  unfold ricciOf
  exact HasDerivAt.fun_sum fun i _ => connection_product_rule g h x i μ ν

/-! ## Contraction commutes with covariant differentiation

The two traces of the varied connection give the two terms of the boundary
vector. We verify the product rule for each trace before taking the divergence.
-/

private def firstTrace (x : Coord) (ρ : Fin 4) : ℝ :=
  ∑ i, ∑ j, g.inv x i j * deltaGamma g h x ρ i j

private def secondTrace (x : Coord) (ρ : Fin 4) : ℝ :=
  ∑ i, ∑ j, g.inv x i ρ * deltaGamma g h x j j i

def palatiniVec (x : Coord) (ρ : Fin 4) : ℝ :=
  firstTrace g h x ρ - secondTrace g h x ρ

theorem palatiniVec_smooth (ρ : Fin 4) :
    ContDiff ℝ ∞ (fun y => palatiniVec g h y ρ) := by
  unfold palatiniVec firstTrace secondTrace
  exact (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (contDiff_matrix_apply g.inv_smooth i j).mul (deltaGamma_smooth g h ρ i j)).sub
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
      (contDiff_matrix_apply g.inv_smooth i ρ).mul (deltaGamma_smooth g h j j i))

theorem palatiniVec_compactSupport (ρ : Fin 4) :
    HasCompactSupport (fun y => palatiniVec g h y ρ) := by
  refine HasCompactSupport.intro h.compactSupport.isCompact fun x hx => ?_
  simp [palatiniVec, firstTrace, secondTrace, deltaGamma_outside g h hx]

private theorem swapLast (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i, ∑ j, ∑ l, f i j l) = ∑ i, ∑ j, ∑ l, f i l j :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem cycleSum (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i, ∑ j, ∑ l, f i j l) = ∑ i, ∑ j, ∑ l, f l i j := by
  rw [Finset.sum_comm]
  exact swapLast _

private theorem swapOuter (f : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ i, ∑ j, ∑ l, f i j l) = ∑ i, ∑ j, ∑ l, f l j i := by
  rw [cycleSum, Finset.sum_comm]

private theorem partial_pairing (x : Coord) (s : Fin 4) (a b : Fin 4 → Fin 4 → Coord → ℝ)
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j)) (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) :
    partialDeriv s (fun y => ∑ i, ∑ j, a i j y * b i j y) x =
      ∑ i, ∑ j, (partialDeriv s (a i j) x * b i j x + a i j x * partialDeriv s (b i j) x) := by
  have hd (i j) := ((ha i j).mul (hb i j)).differentiable (by simp) x
  rw [partialDeriv_sum s (u := fun i y => ∑ j, a i j y * b i j y)
    (fun i _ => DifferentiableAt.fun_sum (fun j _ => hd i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [partialDeriv_sum s (u := fun j y => a i j y * b i j y) (fun j _ => hd i j)]
  exact Finset.sum_congr rfl fun j _ => partialDeriv_mul s
    ((ha i j).differentiable (by simp) x) ((hb i j).differentiable (by simp) x)

private theorem firstTrace_deriv (x : Coord) (s r : Fin 4) :
    ∑ i, ∑ j, g.inv x i j * covDerivDeltaGamma g h x s r i j =
      partialDeriv s (fun y => firstTrace g h y r) x +
        ∑ l, christoffel g x r s l * firstTrace g h x l := by
  let A := g.inv x
  let C := fun i j => christoffel g x i s j
  let D := deltaGamma g h x
  have up : ∑ l, ∑ i, ∑ j, C r l * (A i j * D l i j) =
      ∑ i, ∑ j, ∑ l, A i j * (C r l * D l i j) := by
    rw [cycleSum]
    simp only [mul_left_comm (C r _) (A _ _)]
  have left : ∑ i, ∑ j, ∑ l, A i j * (C l i * D r l j) =
      ∑ i, ∑ j, ∑ l, C i l * A l j * D r i j := by
    rw [swapOuter]
    simp only [← mul_assoc, mul_comm (A _ _) (C _ _)]
  have right : ∑ i, ∑ j, ∑ l, A i j * (C l j * D r i l) =
      ∑ i, ∑ j, ∑ l, C j l * A i l * D r i j := by
    rw [swapLast]
    simp only [← mul_assoc, mul_comm (A _ _) (C _ _)]
  unfold firstTrace covDerivDeltaGamma
  rw [partial_pairing x s (fun i j y => g.inv y i j) (fun i j y => deltaGamma g h y r i j)
    (contDiff_matrix_apply g.inv_smooth) (deltaGamma_smooth g h r)]
  simp only [metric_compat_contra, mul_sub, mul_add, neg_mul, add_mul, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [up, left, right]
  ring

private theorem secondTrace_deriv (x : Coord) (s r : Fin 4) :
    ∑ i, ∑ j, g.inv x i r * covDerivDeltaGamma g h x s j j i =
      partialDeriv s (fun y => secondTrace g h y r) x +
        ∑ l, christoffel g x r s l * secondTrace g h x l := by
  let A := g.inv x
  let C := fun i j => christoffel g x i s j
  let D := deltaGamma g h x
  have up : ∑ l, ∑ i, ∑ j, C r l * (A i l * D j j i) =
      ∑ i, ∑ j, ∑ l, C r l * A i l * D j j i := by
    rw [cycleSum]
    simp only [mul_assoc]
  have left : ∑ i, ∑ j, ∑ l, A i r * (C l i * D j j l) =
      ∑ i, ∑ j, ∑ l, C i l * A l r * D j j i := by
    rw [swapOuter]
    simp only [← mul_assoc, mul_comm (A _ _) (C _ _)]
  have cancel : ∑ i, ∑ j, ∑ l, A i r * (C j l * D l j i) =
      ∑ i, ∑ j, ∑ l, A i r * (C l j * D j l i) := swapLast _
  unfold secondTrace covDerivDeltaGamma
  rw [partial_pairing x s (fun i _ y => g.inv y i r) (fun i j y => deltaGamma g h y j j i)
    (fun i _ => contDiff_matrix_apply g.inv_smooth i r) (fun i j => deltaGamma_smooth g h j j i)]
  simp only [metric_compat_contra, mul_sub, mul_add, neg_mul, add_mul, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [up, left, cancel]
  ring

theorem contracted_palatini_eq_div (x : Coord) :
    g.vol x * (∑ μ, ∑ ν, g.inv x μ ν *
      deriv (fun ε => ricciOf (variedMetricRaw g h ε) x μ ν) 0) =
    ∑ ρ, partialDeriv ρ (fun y => g.vol y * palatiniVec g h y ρ) x := by
  have smooth (r : Fin 4) : DifferentiableAt ℝ (fun y => palatiniVec g h y r) x :=
    (palatiniVec_smooth g h r).differentiable (by simp) x
  rw [voss_weyl_divergence g x (palatiniVec g h) smooth]
  congr 1
  have first : ∑ i, ∑ j, ∑ r, g.inv x i j * covDerivDeltaGamma g h x r r i j =
      ∑ r, ∑ i, ∑ j, g.inv x i j * covDerivDeltaGamma g h x r r i j :=
    (cycleSum (fun r i j => g.inv x i j * covDerivDeltaGamma g h x r r i j)).symm
  have second : ∑ i, ∑ r, ∑ j, g.inv x i r * covDerivDeltaGamma g h x r j j i =
      ∑ r, ∑ i, ∑ j, g.inv x i r * covDerivDeltaGamma g h x r j j i := Finset.sum_comm
  simp only [(palatini_identity g h x _ _).deriv, mul_sub, Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [first, second, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have df : DifferentiableAt ℝ (fun y => firstTrace g h y r) x := by
    unfold firstTrace
    exact (ContDiff.sum (n := ∞) fun i _ => ContDiff.sum fun j _ =>
      (contDiff_matrix_apply g.inv_smooth i j).mul
        (deltaGamma_smooth g h r i j)).differentiable (by simp) x
  have ds : DifferentiableAt ℝ (fun y => secondTrace g h y r) x := by
    unfold secondTrace
    exact (ContDiff.sum (n := ∞) fun i _ => ContDiff.sum fun j _ =>
      (contDiff_matrix_apply g.inv_smooth i r).mul
        (deltaGamma_smooth g h j j i)).differentiable (by simp) x
  rw [firstTrace_deriv, secondTrace_deriv]
  simp only [palatiniVec, partialDeriv_sub r df ds, mul_sub, Finset.sum_sub_distrib]
  ring

/-! ## Pointwise first variation of the Lagrangian density -/

theorem hasDerivAt_variedInv (x : Coord) :
    HasDerivAt (fun ε => variedInv g h ε x) (h.val x) 0 := by
  simpa [variedInv] using (((hasDerivAt_id (0 : ℝ)).smul_const (h.val x)).const_add (g.inv x))

private theorem inverse_deriv (x : Coord) :
    HasDerivAt (fun ε => (variedMetricRaw g h ε x)⁻¹) (h.val x) 0 := by
  obtain ⟨δ, hδ, hd⟩ := exists_pos_variedInv_nondeg g h
  refine (hasDerivAt_variedInv g h x).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with ε he
  exact Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hd ε he x))

theorem hasDerivAt_variedVol (x : Coord) :
    HasDerivAt (fun ε => Real.sqrt |(variedMetricRaw g h ε x).det|)
      (-(1 / 2 : ℝ) * g.vol x * ∑ i, ∑ j, g.val x i j * h.val x i j) 0 := by
  have hn : (variedInv g h 0 x).det ≠ 0 := by rw [variedInv_zero]; exact g.inv_det_ne_zero x
  refine (hasDerivAt_sqrt_abs_inv_det hn (hasDerivAt_variedInv g h x)).congr_deriv ?_
  rw [variedInv_zero, g.inv_inv]
  have hs (i j : Fin 4) : h.val x j i = h.val x i j :=
    congrArg (fun M : Mat4 => M i j) (h.symm x)
  unfold SmoothMetric.vol
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [hs i j]

theorem hasDerivAt_ricciScalar (x : Coord) :
    HasDerivAt (fun ε => ricciScalarOf (variedMetricRaw g h ε) x)
      ((∑ i, ∑ j, h.val x i j * ricci g x i j) +
        ∑ i, ∑ j, g.inv x i j * deriv (fun ε => ricciOf (variedMetricRaw g h ε) x i j) 0) 0 := by
  unfold ricciScalarOf
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ => ?_
  refine ((hasDerivAt_matrix_apply (inverse_deriv g h x) i j).mul
    (palatini_identity g h x i j)).congr_deriv ?_
  rw [variedMetricRaw_zero, (palatini_identity g h x i j).deriv]
  rfl

theorem hasDerivAt_ehDensity (x : Coord) :
    HasDerivAt (fun ε => ehDensityOf (variedMetricRaw g h ε) x)
      ((∑ μ, ∑ ν, einstein g x μ ν * h.val x μ ν) * g.vol x +
        ∑ ρ, partialDeriv ρ (fun y => g.vol y * palatiniVec g h y ρ) x) 0 := by
  refine ((hasDerivAt_ricciScalar g h x).mul (hasDerivAt_variedVol g h x)).congr_deriv ?_
  have pair : ∑ i, ∑ j, einstein g x i j * h.val x i j =
      (∑ i, ∑ j, h.val x i j * ricci g x i j) -
      1 / 2 * ricciScalar g x * ∑ i, ∑ j, g.val x i j * h.val x i j := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change (ricci g x i j - 1 / 2 * ricciScalar g x * g.val x i j) * h.val x i j = _
    ring
  rw [variedMetricRaw_zero, pair, ← contracted_palatini_eq_div]
  unfold ricciScalar SmoothMetric.vol
  ring

end

end RecognitionPhysics.Physics.Gravity
