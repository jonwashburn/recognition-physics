import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Calculus for smooth variations in four coordinates

Coordinate derivatives are evaluations of the Fréchet derivative. For a family
we use the same construction on the product of space and the parameter line.
The order `∞` means smooth. The larger order `ω` means analytic and would
exclude every nonzero compactly supported test function. Use the `_infty`
lemmas for smooth data. The corresponding unsuffixed lemmas for order `⊤`
apply to analytic data.
-/

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace RecognitionPhysics.Physics.Gravity

abbrev Coord := Fin 4 → ℝ

/-- Partial derivative along coordinate `μ` via Fréchet derivative. -/
noncomputable def partialDeriv (μ : Fin 4) (f : Coord → ℝ) (x : Coord) : ℝ :=
  fderiv ℝ f x (Pi.single μ 1)

section Coordinates

variable {f g : Coord → ℝ} {x : Coord} (μ : Fin 4)

theorem hasDerivAt_coordRay (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • (Pi.single μ 1 : Coord))) (partialDeriv μ f x) 0 := by
  have hr : HasDerivAt (fun t : ℝ => x + t • (Pi.single μ 1 : Coord)) (Pi.single μ 1) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single μ 1 : Coord)).const_add x)
  have hd : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (Pi.single μ 1 : Coord)) := by
    simpa using hf.hasFDerivAt
  exact hd.comp_hasDerivAt 0 hr

theorem partialDeriv_eq_deriv (hf : DifferentiableAt ℝ f x) :
    partialDeriv μ f x = deriv (fun t : ℝ => f (x + t • (Pi.single μ 1 : Coord))) 0 :=
  (hasDerivAt_coordRay μ hf).deriv.symm

@[simp]
theorem partialDeriv_const (c : ℝ) (x : Coord) :
    partialDeriv μ (fun _ => c) x = 0 := by
  simp [partialDeriv]

theorem partialDeriv_add (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y => f y + g y) x = partialDeriv μ f x + partialDeriv μ g x := by
  rw [partialDeriv, fderiv_fun_add hf hg]
  rfl

theorem partialDeriv_sub (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y => f y - g y) x = partialDeriv μ f x - partialDeriv μ g x := by
  rw [partialDeriv, fderiv_fun_sub hf hg]
  rfl

theorem partialDeriv_neg (f : Coord → ℝ) (x : Coord) :
    partialDeriv μ (fun y => -f y) x = -partialDeriv μ f x := by
  rw [partialDeriv, fderiv_fun_neg]
  rfl

theorem partialDeriv_const_mul (c : ℝ) (hf : DifferentiableAt ℝ f x) :
    partialDeriv μ (fun y => c * f y) x = c * partialDeriv μ f x := by
  rw [partialDeriv, fderiv_const_mul hf c]
  rfl

theorem partialDeriv_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv μ (fun y => f y * g y) x =
      partialDeriv μ f x * g x + f x * partialDeriv μ g x := by
  rw [partialDeriv, fderiv_fun_mul hf hg, add_comm, mul_comm _ (g x)]
  rfl

theorem partialDeriv_sum {ι : Type*} {s : Finset ι} {u : ι → Coord → ℝ}
    (hu : ∀ i ∈ s, DifferentiableAt ℝ (u i) x) :
    partialDeriv μ (fun y => ∑ i ∈ s, u i y) x = ∑ i ∈ s, partialDeriv μ (u i) x := by
  rw [partialDeriv, fderiv_fun_sum hu, ContinuousLinearMap.sum_apply]
  rfl

theorem partialDeriv_contDiffAt_infty (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (partialDeriv μ f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem partialDeriv_contDiffAt (hf : ContDiffAt ℝ ⊤ f x) :
    ContDiffAt ℝ ⊤ (partialDeriv μ f) x :=
  (hf.fderiv_right (m := ⊤) le_top).clm_apply contDiffAt_const

theorem partialDeriv_contDiff_infty (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialDeriv μ f) :=
  contDiff_iff_contDiffAt.mpr fun _ => partialDeriv_contDiffAt_infty μ hf.contDiffAt

theorem partialDeriv_contDiff (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ ⊤ (partialDeriv μ f) :=
  contDiff_iff_contDiffAt.mpr fun _ => partialDeriv_contDiffAt μ hf.contDiffAt

theorem partialDeriv_eq_zero_of_eq_zero_on (hf : f =ᶠ[𝓝 x] 0) :
    partialDeriv μ f x = 0 := by
  rw [partialDeriv, hf.fderiv_eq, fderiv_zero]
  rfl

theorem tsupport_partialDeriv_subset (f : Coord → ℝ) :
    tsupport (partialDeriv μ f) ⊆ tsupport f := by
  refine Subset.trans ?_ (tsupport_fderiv_subset ℝ)
  apply closure_mono
  intro y hy h
  exact hy (by rw [partialDeriv, h]; rfl)

theorem hasCompactSupport_partialDeriv (hf : HasCompactSupport f) :
    HasCompactSupport (partialDeriv μ f) :=
  hf.isCompact.of_isClosed_subset (isClosed_tsupport _) (tsupport_partialDeriv_subset μ f)

/-- Differentiate the evaluation at a fixed vector by composing with the linear
evaluation map. The two arguments of the second derivative retain their order. -/
private theorem hasFDerivAt_eval_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {p : E} (hu : ContDiffAt ℝ ∞ u p) (v : E) :
    HasFDerivAt (fun q => fderiv ℝ u q v) ((fderiv ℝ (fderiv ℝ u) p).flip v) p := by
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd.hasFDerivAt

private theorem symm_second {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} {p : E} (hu : ContDiffAt ℝ ∞ u p) : IsSymmSndFDerivAt ℝ u p := by
  apply hu.isSymmSndFDerivAt
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)

theorem partialDeriv_comm_infty (ν : Fin 4) (hf : ContDiff ℝ ∞ f) (x : Coord) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x := by
  have h : ContDiffAt ℝ ∞ f x := hf.contDiffAt
  unfold partialDeriv
  rw [(hasFDerivAt_eval_fderiv h (Pi.single ν 1)).fderiv,
      (hasFDerivAt_eval_fderiv h (Pi.single μ 1)).fderiv]
  exact symm_second h _ _

theorem partialDeriv_comm (ν : Fin 4) (hf : ContDiff ℝ ⊤ f) (x : Coord) :
    partialDeriv μ (partialDeriv ν f) x = partialDeriv ν (partialDeriv μ f) x :=
  partialDeriv_comm_infty μ ν (hf.of_le le_top) x

end Coordinates

section Families

variable {F : Coord → ℝ → ℝ} {δ : ℝ} {x : Coord} {ε : ℝ}

private theorem smoothAt_pair {n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n (Function.uncurry F) (univ ×ˢ ball 0 δ)) (hε : ε ∈ ball 0 δ) :
    ContDiffAt ℝ n (Function.uncurry F) (x, ε) :=
  hF.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ x, hε⟩)

/-- On a parameter line the tangent vector has only its last component nonzero. -/
private theorem hasDerivAt_param
    (h : DifferentiableAt ℝ (Function.uncurry F) (x, ε)) :
    HasDerivAt (F x) (fderiv ℝ (Function.uncurry F) (x, ε) (0, 1)) ε :=
  (h.hasFDerivAt.comp ε (hasFDerivAt_prodMk_right x ε)).hasDerivAt

private theorem partialDeriv_slice (μ : Fin 4)
    (h : DifferentiableAt ℝ (Function.uncurry F) (x, ε)) :
    partialDeriv μ (fun y => F y ε) x =
      fderiv ℝ (Function.uncurry F) (x, ε) (Pi.single μ 1, 0) := by
  have hd := h.hasFDerivAt.comp (f := fun y => (y, ε)) x (hasFDerivAt_prodMk_left x ε)
  exact DFunLike.congr_fun hd.fderiv (Pi.single μ 1)

private theorem contDiffOn_paramDeriv_of_le {m n : WithTop ℕ∞}
    (hF : ContDiffOn ℝ n (Function.uncurry F) (univ ×ˢ ball 0 δ)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun p : Coord × ℝ => deriv (F p.1) p.2) (univ ×ˢ ball 0 δ) := by
  have hd := hF.fderiv_of_isOpen (isOpen_univ.prod isOpen_ball) hmn
  have hn : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp (le_trans le_add_self hmn)
  refine (hd.clm_apply (contDiffOn_const (c := ((0, 1) : Coord × ℝ)))).congr ?_
  intro p hp
  exact (hasDerivAt_param ((smoothAt_pair hF hp.2).differentiableAt hn)).deriv

theorem contDiffOn_paramDeriv_infty
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ ball 0 δ)) :
    ContDiffOn ℝ ∞ (fun p : Coord × ℝ => deriv (F p.1) p.2) (univ ×ˢ ball 0 δ) :=
  contDiffOn_paramDeriv_of_le hF (by simp)

theorem contDiffOn_paramDeriv
    (hF : ContDiffOn ℝ ⊤ (Function.uncurry F) (univ ×ˢ ball 0 δ)) :
    ContDiffOn ℝ ⊤ (fun p : Coord × ℝ => deriv (F p.1) p.2) (univ ×ˢ ball 0 δ) :=
  contDiffOn_paramDeriv_of_le hF le_top

theorem contDiff_paramDeriv_zero_infty (hδ : 0 < δ)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ ball 0 δ)) :
    ContDiff ℝ ∞ (fun x : Coord => deriv (F x) 0) :=
  (contDiffOn_paramDeriv_infty hF).comp_contDiff (contDiff_id.prodMk (contDiff_const (c := 0)))
    (fun x => ⟨mem_univ x, mem_ball_self hδ⟩)

theorem contDiff_paramDeriv_zero (hδ : 0 < δ)
    (hF : ContDiffOn ℝ ⊤ (Function.uncurry F) (univ ×ˢ ball 0 δ)) :
    ContDiff ℝ ⊤ (fun x : Coord => deriv (F x) 0) :=
  (contDiffOn_paramDeriv hF).comp_contDiff (contDiff_id.prodMk (contDiff_const (c := 0)))
    (fun x => ⟨mem_univ x, mem_ball_self hδ⟩)

private theorem contDiffOn_partialDeriv_param_of_le {m n : WithTop ℕ∞} (μ : Fin 4)
    (hF : ContDiffOn ℝ n (Function.uncurry F) (univ ×ˢ ball 0 δ)) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun p : Coord × ℝ => partialDeriv μ (fun y => F y p.2) p.1)
      (univ ×ˢ ball 0 δ) := by
  have hd := hF.fderiv_of_isOpen (isOpen_univ.prod isOpen_ball) hmn
  have hn : n ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp (le_trans le_add_self hmn)
  refine (hd.clm_apply (contDiffOn_const (c := ((Pi.single μ 1, 0) : Coord × ℝ)))).congr ?_
  intro p hp
  exact partialDeriv_slice μ ((smoothAt_pair hF hp.2).differentiableAt hn)

theorem contDiffOn_partialDeriv_param_infty (μ : Fin 4)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ ball 0 δ)) :
    ContDiffOn ℝ ∞ (fun p : Coord × ℝ => partialDeriv μ (fun y => F y p.2) p.1)
      (univ ×ˢ ball 0 δ) :=
  contDiffOn_partialDeriv_param_of_le μ hF (by simp)

theorem contDiffOn_partialDeriv_param (μ : Fin 4)
    (hF : ContDiffOn ℝ ⊤ (Function.uncurry F) (univ ×ˢ ball 0 δ)) :
    ContDiffOn ℝ ⊤ (fun p : Coord × ℝ => partialDeriv μ (fun y => F y p.2) p.1)
      (univ ×ˢ ball 0 δ) :=
  contDiffOn_partialDeriv_param_of_le μ hF le_top

/-- Spatial differentiation commutes with taking the first variation. Both
orders evaluate the same Hessian on the spatial and parameter tangent vectors. -/
theorem hasDerivAt_partialDeriv_param_infty (hδ : 0 < δ)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ ball 0 δ)) (x : Coord) (μ : Fin 4) :
    HasDerivAt (fun ε => partialDeriv μ (fun y => F y ε) x)
      (partialDeriv μ (fun y => deriv (F y) 0) x) 0 := by
  have h : ∀ y : Coord, ContDiffAt ℝ ∞ (Function.uncurry F) (y, 0) :=
    fun _ => smoothAt_pair hF (mem_ball_self hδ)
  let v : Coord × ℝ := (Pi.single μ 1, 0)
  let w : Coord × ℝ := (0, 1)
  have hx := (hasFDerivAt_eval_fderiv (h x) w).comp (f := fun y => (y, (0 : ℝ))) x
    (hasFDerivAt_prodMk_left x (0 : ℝ))
  have ht := (hasFDerivAt_eval_fderiv (h x) v).comp (f := fun t : ℝ => (x, t)) 0
    (hasFDerivAt_prodMk_right x (0 : ℝ))
  have he : (fun y => deriv (F y) 0) = fun y => fderiv ℝ (Function.uncurry F) (y, 0) w :=
    funext fun y => (hasDerivAt_param ((h y).differentiableAt (by simp))).deriv
  rw [he]
  have hv : partialDeriv μ (fun y => fderiv ℝ (Function.uncurry F) (y, 0) w) x =
      fderiv ℝ (fderiv ℝ (Function.uncurry F)) (x, 0) v w :=
    DFunLike.congr_fun hx.fderiv (Pi.single μ 1)
  rw [hv, symm_second (h x) v w]
  refine ht.hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
  exact partialDeriv_slice μ ((smoothAt_pair hF ht).differentiableAt (by simp))

theorem hasDerivAt_partialDeriv_param (hδ : 0 < δ)
    (hF : ContDiffOn ℝ ⊤ (Function.uncurry F) (univ ×ˢ ball 0 δ)) (x : Coord) (μ : Fin 4) :
    HasDerivAt (fun ε => partialDeriv μ (fun y => F y ε) x)
      (partialDeriv μ (fun y => deriv (F y) 0) x) 0 :=
  hasDerivAt_partialDeriv_param_infty hδ (hF.of_le le_top) x μ

variable {K : Set Coord}

private theorem deriv_zero_off (hsupp : ∀ y ∉ K, ∀ t ∈ ball 0 δ, F y t = 0)
    (hx : x ∉ K) (hε : ε ∈ ball 0 δ) : deriv (F x) ε = 0 := by
  have he : F x =ᶠ[𝓝 ε] fun _ => 0 :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hε) (fun t ht => hsupp x hx t ht)
  rw [he.deriv_eq, deriv_const]

theorem deriv_eq_zero_of_zero_outside (hδ : 0 < δ)
    (hsupp : ∀ y ∉ K, ∀ t ∈ ball 0 δ, F y t = 0) :
    ∀ y ∉ K, deriv (F y) 0 = 0 :=
  fun _ hy => deriv_zero_off hsupp hy (mem_ball_self hδ)

theorem hasCompactSupport_paramDeriv_zero (hδ : 0 < δ) (hK : IsCompact K)
    (hsupp : ∀ y ∉ K, ∀ t ∈ ball 0 δ, F y t = 0) :
    HasCompactSupport (fun y => deriv (F y) 0) :=
  HasCompactSupport.intro hK (deriv_eq_zero_of_zero_outside hδ hsupp)

end Families

/-- Bound the derivative on the compact cylinder of half the parameter radius.
It vanishes off the spatial support, so the bound times the indicator of
that support gives an integrable majorant independent of the parameter. -/
theorem hasDerivAt_integral_of_smooth_compact_infty {F : Coord → ℝ → ℝ} {K : Set Coord} {δ : ℝ}
    (hδ : 0 < δ) (hK : IsCompact K)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ ball 0 δ))
    (hsupp : ∀ x ∉ K, ∀ ε ∈ ball 0 δ, F x ε = 0) :
    HasDerivAt (fun ε => ∫ x : Coord, F x ε) (∫ x : Coord, deriv (F x) 0) 0 := by
  have hsub : closedBall (0 : ℝ) (δ / 2) ⊆ ball 0 δ :=
    closedBall_subset_ball (half_lt_self hδ)
  have hc := (contDiffOn_paramDeriv_infty hF).continuousOn.mono (prod_mono (subset_univ K) hsub)
  obtain ⟨M, hM⟩ := (hK.prod (isCompact_closedBall 0 (δ / 2))).exists_bound_of_continuousOn hc
  have hslice (t : ℝ) (ht : t ∈ ball 0 δ) : Continuous (fun x => F x t) :=
    (hF.comp_contDiff (contDiff_id.prodMk (contDiff_const (c := t)))
      (fun x => ⟨mem_univ x, ht⟩)).continuous
  have hzero := mem_ball_self (x := (0 : ℝ)) hδ
  have hcomp : HasCompactSupport (fun x => F x 0) :=
    HasCompactSupport.intro hK fun x hx => hsupp x hx 0 hzero
  have hbound : Integrable (K.indicator (fun _ => M)) volume :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x => F x t) (F' := fun t x => deriv (F x) t) (half_pos hδ) ?_
    ((hslice 0 hzero).integrable_of_hasCompactSupport hcomp)
    (contDiff_paramDeriv_zero_infty hδ hF).continuous.aestronglyMeasurable ?_ hbound ?_).2
  · filter_upwards [ball_mem_nhds (0 : ℝ) hδ] with t ht
    exact (hslice t ht).aestronglyMeasurable
  · refine ae_of_all _ fun x t ht => ?_
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hM (x, t) ⟨hx, ball_subset_closedBall ht⟩
    · simp only [indicator_of_notMem hx, deriv_zero_off hsupp hx (hsub (ball_subset_closedBall ht)),
        norm_zero, le_refl]
  · refine ae_of_all _ fun x t ht => ?_
    have hd := hasDerivAt_param ((smoothAt_pair (x := x) hF
      (hsub (ball_subset_closedBall ht))).differentiableAt (by simp))
    exact hd.differentiableAt.hasDerivAt

theorem hasDerivAt_integral_of_smooth_compact {F : Coord → ℝ → ℝ} {K : Set Coord} {δ : ℝ}
    (hδ : 0 < δ) (hK : IsCompact K)
    (hF : ContDiffOn ℝ ⊤ (Function.uncurry F) (univ ×ˢ ball 0 δ))
    (hsupp : ∀ x ∉ K, ∀ ε ∈ ball 0 δ, F x ε = 0) :
    HasDerivAt (fun ε => ∫ x : Coord, F x ε) (∫ x : Coord, deriv (F x) 0) 0 :=
  hasDerivAt_integral_of_smooth_compact_infty hδ hK (hF.of_le le_top) hsupp

section Divergence

/-- Inserting the missing coordinate parametrizes an affine line with unit
coordinate velocity. -/
private theorem hasDerivAt_insert (μ : Fin 4) (y : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => μ.insertNth (α := fun _ => ℝ) s y)
      (Pi.single μ 1 : Coord) t := by
  apply hasDerivAt_pi.mpr
  intro j
  refine μ.succAboveCases ?_ ?_ j
  · simpa using hasDerivAt_id t
  · intro i
    simpa [Pi.single_eq_of_ne (μ.succAbove_ne i)] using hasDerivAt_const t (y i)

/-- A single radius enclosing the support works for every parallel line. -/
private theorem integral_partialDeriv_line {f : Coord → ℝ} (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 < R) (hb : tsupport f ⊆ ball 0 R) (μ : Fin 4) (y : Fin 3 → ℝ) :
    (∫ t : ℝ, partialDeriv μ f (μ.insertNth (α := fun _ => ℝ) t y)) = 0 := by
  let line : ℝ → Coord := fun t => μ.insertNth (α := fun _ => ℝ) t y
  have hline (t : ℝ) : HasDerivAt line (Pi.single μ 1) t := hasDerivAt_insert μ y t
  have hd (t : ℝ) : HasDerivAt (f ∘ line) (partialDeriv μ f (line t)) t :=
    (hf.differentiable (by simp) (line t)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hc : Continuous (fun t => partialDeriv μ f (line t)) :=
    (partialDeriv_contDiff_infty μ hf).continuous.comp
      (continuous_iff_continuousAt.mpr fun t => (hline t).continuousAt)
  have hout (t : ℝ) (ht : R ≤ |t|) : line t ∉ tsupport f := by
    intro h
    have hlt := (norm_le_pi_norm (line t) μ).trans_lt (mem_ball_zero_iff.mp (hb h))
    exact ht.not_gt (by simpa [line] using hlt)
  have hz (t : ℝ) (ht : t ∉ Ioc (-R) R) : partialDeriv μ f (line t) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hRt : R ≤ |t| := le_of_not_gt fun h => ht ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
    exact hout t hRt (tsupport_partialDeriv_subset μ f h)
  change (∫ t : ℝ, partialDeriv μ f (line t)) = 0
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← intervalIntegral.integral_of_le (neg_le_self hR.le),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc.intervalIntegrable _ _)]
  simp only [Function.comp_apply, image_eq_zero_of_notMem_tsupport (hout R (le_abs_self _)),
    image_eq_zero_of_notMem_tsupport (hout (-R) (by rw [abs_neg]; exact le_abs_self _)), sub_self]

/-- Split off coordinate `μ` by a volume-preserving equivalence. Fubini and
the fundamental theorem of calculus leave only the two zero boundary values. -/
theorem integral_partialDeriv_eq_zero_infty {f : Coord → ℝ} (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) (μ : Fin 4) : (∫ x : Coord, partialDeriv μ f x) = 0 := by
  obtain ⟨R, hR, hb⟩ := hsupp.isCompact.isBounded.subset_ball_lt 0 0
  have hi : Integrable (partialDeriv μ f) :=
    (partialDeriv_contDiff_infty μ hf).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv μ hsupp)
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) μ).symm
  rw [← hp.integral_comp' (partialDeriv μ f)]
  refine (integral_prod_symm _ (hp.integrable_comp_of_integrable hi)).trans ?_
  refine Eq.trans (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_) (by simp)
  exact ae_of_all _ fun y => integral_partialDeriv_line hf hR hb μ y

theorem integral_partialDeriv_eq_zero {f : Coord → ℝ} (hf : ContDiff ℝ ⊤ f)
    (hsupp : HasCompactSupport f) (μ : Fin 4) : (∫ x : Coord, partialDeriv μ f x) = 0 :=
  integral_partialDeriv_eq_zero_infty (hf.of_le le_top) hsupp μ

end Divergence

/-- Pull a Euclidean bump back to the coordinate chart. Each component norm
is bounded by the Euclidean norm, so the same outer radius works for the
supremum norm on `Coord`. -/
theorem exists_smooth_compact_bump (x₀ : Coord) {r : ℝ} (hr : 0 < r) :
    ∃ φ : Coord → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ x, 0 ≤ φ x) ∧ 0 < φ x₀ ∧ ∀ x, r ≤ ‖x - x₀‖ → φ x = 0 := by
  let e := (EuclideanSpace.equiv (Fin 4) ℝ).symm
  let b : ContDiffBump (e x₀) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b ∘ e, b.contDiff.comp e.contDiff, b.hasCompactSupport.comp_homeomorph e.toHomeomorph,
    fun _ => b.nonneg, b.pos_of_mem_ball (mem_ball_self hr), ?_⟩
  intro x hx
  apply b.zero_of_le_dist
  rw [dist_eq_norm, ← map_sub]
  exact hx.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun i => PiLp.norm_apply_le (e (x - x₀)) i))

/-- The fundamental lemma of the calculus of variations for a continuous
density. Scaling a nonnegative bump by the value at the center treats both
possible signs with the same test function. -/
theorem eq_zero_of_integral_mul_eq_zero {f : Coord → ℝ} (hf : Continuous f)
    (hzero : ∀ φ : Coord → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x : Coord, f x * φ x) = 0) : ∀ x : Coord, f x = 0 := by
  intro x₀
  by_contra hne
  have hpos : 0 < f x₀ * f x₀ := mul_self_pos.mpr hne
  have hnear : ∀ᶠ x in 𝓝 x₀, 0 < f x * f x₀ :=
    (hf.mul continuous_const).continuousAt.eventually (lt_mem_nhds hpos)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  obtain ⟨ψ, hψ, hc, hn, hp, hs⟩ := exists_smooth_compact_bump x₀ hr
  let φ : Coord → ℝ := fun x => f x₀ * ψ x
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul hψ
  have hK : HasCompactSupport φ := hc.mul_left (f := fun _ => f x₀)
  have hnn : 0 ≤ (fun x => f x * φ x) := by
    intro x
    change 0 ≤ f x * (f x₀ * ψ x)
    rw [← mul_assoc]
    rcases lt_or_ge ‖x - x₀‖ r with hx | hx
    · exact mul_nonneg (hball (by rwa [dist_eq_norm])).le (hn x)
    · rw [hs x hx, mul_zero]
  have hcenter : f x₀ * φ x₀ ≠ 0 := by
    simpa only [φ, mul_assoc] using (mul_pos hpos hp).ne'
  have hi : 0 < ∫ x : Coord, f x * φ x :=
    (hf.mul hφ.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hK.mul_left hnn hcenter
  exact hi.ne' (hzero φ hφ hK)

end RecognitionPhysics.Physics.Gravity
