import RecognitionPhysics.Derivation.ConstantsOfNature.NativePositiveSelfAdjointHeatBasic

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeFullSourceEuclideanKernel

open Filter
open RecognitionPhysics.Derivation.Foundation
open RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open NativeSelfAdjointCommutation NativeSelfAdjointStrongApprox
open NativeSelfAdjointFlowLimit
open scoped Topology InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

def approximateHeat (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t : ℝ) : E →L[ℂ] E := boundedHeat (approximation A hA n) t

theorem approximation_positive (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (n : ℕ) (x : E) :
    0 ≤ (inner ℂ x (approximation A hA n x)).re :=
  regularized_positive A hA hp _ _ x

theorem approximateHeat_contraction (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    ‖approximateHeat A hA n t x‖ ≤ ‖x‖ :=
  boundedHeat_contraction _ (approximation_positive A hA hp n) t ht x

theorem approximateHeat_dist_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x y : E) :
    dist (approximateHeat A hA n t x) (approximateHeat A hA n t y) ≤ dist x y :=
  boundedHeat_dist_le _ (approximation_positive A hA hp n) t ht x y

theorem approximateHeat_comparison (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (m n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    dist (approximateHeat A hA m t x) (approximateHeat A hA n t x) ≤
      t * dist (approximation A hA m x) (approximation A hA n x) := by
  simpa only [dist_eq_norm, ContinuousLinearMap.sub_apply] using
    boundedHeat_comparison _ _ (approximation_positive A hA hp m)
      (approximation_positive A hA hp n) (regularized_commute A hA _ _ _ _) t ht x

theorem approximateHeat_cauchy_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (x : A.domain) :
    CauchySeq (fun n => approximateHeat A hA n t (x : E)) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (approximation_tendsto A hA x).cauchySeq
    (ε / (t + 1)) (div_pos hε (by positivity))
  refine ⟨N, fun m hm n hn => ?_⟩
  have hd := hN m hm n hn
  have hc := approximateHeat_comparison A hA hp m n t ht (x : E)
  have hh := mul_lt_mul_of_pos_right hd (by positivity : 0 < t + 1)
  rw [div_mul_cancel₀ _ (by positivity : t + 1 ≠ 0)] at hh
  nlinarith [(show 0 ≤ dist (approximation A hA m (x : E)) (approximation A hA n (x : E)) from dist_nonneg)]

theorem approximateHeat_cauchy (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    CauchySeq (fun n => approximateHeat A hA n t x) := by
  apply Metric.cauchySeq_iff.2
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hA.dense_domain.exists_dist_lt x (by positivity : 0 < ε / 4)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1
    (approximateHeat_cauchy_domain A hA hp t ht ⟨y, hy⟩) (ε / 2) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have he : dist (approximateHeat A hA m t x) (approximateHeat A hA n t x) ≤
      dist x y + dist (approximateHeat A hA m t y) (approximateHeat A hA n t y) +
        dist y x := by
    calc
      _ ≤ dist (approximateHeat A hA m t x) (approximateHeat A hA m t y) +
          (dist (approximateHeat A hA m t y) (approximateHeat A hA n t y) +
            dist (approximateHeat A hA n t y) (approximateHeat A hA n t x)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ ≤ _ := by
        have hm' := approximateHeat_dist_le A hA hp m t ht x y
        have hn' := approximateHeat_dist_le A hA hp n t ht y x
        linarith
  rw [dist_comm y x] at he
  have hd := hN m hm n hn
  linarith

def heatVector (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (x : E) : E :=
  if ht : 0 ≤ t then
    Classical.choose (cauchySeq_tendsto_of_complete (approximateHeat_cauchy A hA hp t ht x))
  else x

theorem approximateHeat_tendsto (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    Tendsto (fun n => approximateHeat A hA n t x) atTop (𝓝 (heatVector A hA hp t x)) := by
  rw [heatVector, dif_pos ht]
  exact Classical.choose_spec
    (cauchySeq_tendsto_of_complete (approximateHeat_cauchy A hA hp t ht x))

theorem heatVector_add (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (x y : E) :
    heatVector A hA hp t (x + y) = heatVector A hA hp t x + heatVector A hA hp t y := by
  by_cases ht : 0 ≤ t
  · apply tendsto_nhds_unique (approximateHeat_tendsto A hA hp t ht (x + y))
    simpa only [map_add] using
      (approximateHeat_tendsto A hA hp t ht x).add (approximateHeat_tendsto A hA hp t ht y)
  · simp [heatVector, ht]

theorem heatVector_smul (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (c : ℂ) (x : E) :
    heatVector A hA hp t (c • x) = c • heatVector A hA hp t x := by
  by_cases ht : 0 ≤ t
  · apply tendsto_nhds_unique (approximateHeat_tendsto A hA hp t ht (c • x))
    simpa only [map_smul] using (approximateHeat_tendsto A hA hp t ht x).const_smul c
  · simp [heatVector, ht]

theorem heatVector_norm_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (x : E) : ‖heatVector A hA hp t x‖ ≤ ‖x‖ := by
  by_cases ht : 0 ≤ t
  · exact le_of_tendsto (approximateHeat_tendsto A hA hp t ht x).norm
      (Eventually.of_forall fun n => approximateHeat_contraction A hA hp n t ht x)
  · simp [heatVector, ht]

def heat (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := heatVector A hA hp t
      map_add' := heatVector_add A hA hp t
      map_smul' := heatVector_smul A hA hp t }
    1 (by intro x; simpa using heatVector_norm_le A hA hp t x)

theorem heat_apply (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (x : E) :
    heat A hA hp t x = heatVector A hA hp t x := rfl

theorem heat_zero (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (x : E) : heat A hA hp 0 x = x := by
  apply tendsto_nhds_unique (approximateHeat_tendsto A hA hp 0 le_rfl x)
  simpa only [approximateHeat, boundedHeat_zero, ContinuousLinearMap.one_apply] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))

theorem heat_norm_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (x : E) : ‖heat A hA hp t x‖ ≤ ‖x‖ :=
  heatVector_norm_le A hA hp t x

theorem heat_dist_le (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (x y : E) :
    dist (heat A hA hp t x) (heat A hA hp t y) ≤ dist x y := by
  simpa only [dist_eq_norm, ← map_sub] using heat_norm_le A hA hp t (x - y)

theorem approximateHeat_moving (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (t : ℝ) (ht : 0 ≤ t)
    {y : ℕ → E} {z : E} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => approximateHeat A hA n t (y n)) atTop (𝓝 (heat A hA hp t z)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hy (ε / 2) (by positivity),
    Metric.tendsto_nhds.1 (approximateHeat_tendsto A hA hp t ht z)
      (ε / 2) (by positivity)] with n hn hm
  change dist (approximateHeat A hA n t z) (heat A hA hp t z) < ε / 2 at hm
  have hd := dist_triangle (approximateHeat A hA n t (y n))
    (approximateHeat A hA n t z) (heat A hA hp t z)
  have hc := approximateHeat_dist_le A hA hp n t ht (y n) z
  linarith

theorem heat_semigroup (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (x : E) :
    heat A hA hp (s + t) x = heat A hA hp s (heat A hA hp t x) := by
  apply tendsto_nhds_unique (approximateHeat_tendsto A hA hp (s + t) (add_nonneg hs ht) x)
  simpa only [approximateHeat, boundedHeat_add, ContinuousLinearMap.mul_apply] using
    approximateHeat_moving A hA hp s hs (approximateHeat_tendsto A hA hp t ht x)

theorem heat_error_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : A.domain) :
    dist (approximateHeat A hA n t (x : E)) (heat A hA hp t (x : E)) ≤
      t * dist (approximation A hA n (x : E)) (A x) := by
  have hl : Tendsto (fun m => dist (approximateHeat A hA n t (x : E))
      (approximateHeat A hA m t (x : E))) atTop
      (𝓝 (dist (approximateHeat A hA n t (x : E)) (heat A hA hp t (x : E)))) :=
    tendsto_const_nhds.dist (approximateHeat_tendsto A hA hp t ht (x : E))
  have hr : Tendsto (fun m => t * dist (approximation A hA n (x : E))
      (approximation A hA m (x : E))) atTop
      (𝓝 (t * dist (approximation A hA n (x : E)) (A x))) :=
    (tendsto_const_nhds.dist (approximation_tendsto A hA x)).const_mul t
  exact le_of_tendsto_of_tendsto hl hr
    (Eventually.of_forall fun m => approximateHeat_comparison A hA hp n m t ht (x : E))

theorem heat_error_near_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : E) (y : A.domain) :
    dist (approximateHeat A hA n t x) (heat A hA hp t x) ≤
      2 * dist x (y : E) + t * dist (approximation A hA n (y : E)) (A y) := by
  have hm := approximateHeat_dist_le A hA hp n t ht x (y : E)
  have hn := heat_dist_le A hA hp t (y : E) x
  have hd := heat_error_domain A hA hp n t ht y
  have hh := (dist_triangle (approximateHeat A hA n t x)
    (approximateHeat A hA n t (y : E)) (heat A hA hp t x)).trans
      (add_le_add le_rfl (dist_triangle (approximateHeat A hA n t (y : E))
        (heat A hA hp t (y : E)) (heat A hA hp t x)))
  rw [dist_comm (y : E) x] at hn
  linarith

theorem approximateHeat_uniform (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (T : ℝ) (hT : 0 ≤ T) (x : E) :
    TendstoUniformlyOn (fun n t => approximateHeat A hA n t x)
      (fun t => heat A hA hp t x) atTop (Set.Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hA.dense_domain.exists_dist_lt x (by positivity : 0 < ε / 4)
  let v : A.domain := ⟨y, hy⟩
  have hδ : 0 < ε / (2 * (T + 1)) := div_pos hε (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 (approximation_tendsto A hA v)
    (ε / (2 * (T + 1))) hδ] with n hn
  intro t ht
  rw [dist_comm]
  have he := heat_error_near_domain A hA hp n t ht.1 x v
  have hh := mul_lt_mul_of_pos_right hn (by positivity : 0 < 2 * (T + 1))
  rw [div_mul_cancel₀ _ (by positivity : 2 * (T + 1) ≠ 0)] at hh
  have hmul := mul_le_mul_of_nonneg_right ht.2
    ((show 0 ≤ dist (approximation A hA n (v : E)) (A v) from dist_nonneg))
  change dist x (v : E) < ε / 4 at hxy
  nlinarith [(show 0 ≤ dist (approximation A hA n (v : E)) (A v) from dist_nonneg)]

theorem heat_continuousOn (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (T : ℝ) (hT : 0 ≤ T) (x : E) :
    ContinuousOn (fun t => heat A hA hp t x) (Set.Icc 0 T) :=
  (approximateHeat_uniform A hA hp T hT x).continuousOn
    ((Eventually.of_forall fun n =>
      (boundedHeat_continuous (approximation A hA n) x).continuousOn).frequently)

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeFullSourceEuclideanKernel
