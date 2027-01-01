import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.WeylStepL2
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open MeasureTheory Filter Set
open scoped Topology

theorem ae_eq_zero_of_mesh_integrals {δ : ℕ → ℝ}
    (hpos : ∀ j, 0 < δ j) (hlim : Tendsto δ atTop (𝓝 0))
    {f : ℝ → ℂ} (hf : LocallyIntegrable f volume)
    (hz : ∀ x, ∀ᶠ j in atTop, ∫ y in meshCell (δ j) ⌊x / δ j⌋, f y = 0) :
    f =ᵐ[volume] 0 := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume hf 1] with x hx
  let q : ℕ → ℤ := fun j => ⌊x / δ j⌋
  let w : ℕ → ℝ := fun j => ((q j : ℝ) + 1 / 2) * δ j
  let radius : ℕ → ℝ := fun j => δ j / 2
  have hr : Tendsto radius atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [radius] using hlim.div_const 2
    · exact Eventually.of_forall (fun j => by
        change 0 < δ j / 2
        exact div_pos (hpos j) (by norm_num))
  have hb (j : ℕ) : Metric.closedBall (w j) (radius j) =
      Icc ((q j : ℝ) * δ j) (((q j : ℝ) + 1) * δ j) := by
    rw [Real.closedBall_eq_Icc]
    dsimp [w, radius]
    congr 1 <;> ring
  have hm (j : ℕ) : x ∈ Metric.closedBall (w j) (radius j) := by
    rw [hb, mem_Icc]
    have hlo := Int.floor_le (x / δ j)
    have hhi := Int.lt_floor_add_one (x / δ j)
    exact ⟨(le_div_iff₀ (hpos j)).mp hlo, le_of_lt ((div_lt_iff₀ (hpos j)).mp hhi)⟩
  have hav := hx w radius hr (Eventually.of_forall (fun j => by simpa using hm j))
  have hzero : (fun j => ⨍ y in Metric.closedBall (w j) (radius j), f y) =ᶠ[atTop] 0 := by
    filter_upwards [hz x] with j hj
    rw [setAverage_eq, hb, integral_Icc_eq_integral_Ico]
    change _ • (∫ y in meshCell (δ j) ⌊x / δ j⌋, f y) = 0
    rw [hj, smul_zero]
  exact tendsto_nhds_unique hav (tendsto_const_nhds.congr' hzero.symm)

def dyadicSize (j : ℕ) : ℕ := (2^j) * (2^j) * 8

instance dyadicSize_neZero (j : ℕ) : NeZero (dyadicSize j) :=
  ⟨by unfold dyadicSize; positivity⟩

theorem dyadic_mesh_div (j : ℕ) :
    weylMesh (dyadicSize j) = weylMesh 8 / ((2 : ℝ)^j) := by
  simpa only [dyadicSize, Nat.cast_pow, Nat.cast_ofNat] using weylMesh_refine 8 (2^j)

theorem dyadic_mesh_tendsto :
    Tendsto (fun j => weylMesh (dyadicSize j)) atTop (𝓝 0) := by
  simp_rw [dyadic_mesh_div, div_eq_mul_inv, ← inv_pow]
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ by norm_num)
      (show (2 : ℝ)⁻¹ < 1 by norm_num)).const_mul (weylMesh 8)

theorem dyadic_radius (j : ℕ) :
    ((4 * (2^j) * (2^j) : ℕ) : ℝ) * weylMesh (dyadicSize j) =
      (4 * weylMesh 8) * (2 : ℝ)^j := by
  rw [dyadic_mesh_div]
  push_cast
  have hp : (2 : ℝ)^j ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

theorem floor_centered_of_radius (H : ℕ) (δ x : ℝ) (hδ : 0 < δ)
    (hx : |x| < (H : ℝ) * δ) :
    -((2 * H : ℕ) : ℤ) ≤ 2 * ⌊x / δ⌋ ∧ 2 * ⌊x / δ⌋ < ((2 * H : ℕ) : ℤ) := by
  have hlo : -(H : ℤ) ≤ ⌊x / δ⌋ := by
    apply Int.le_floor.mpr
    push_cast
    change -(H : ℝ) ≤ x / δ
    apply (le_div_iff₀ hδ).2
    simpa only [neg_mul] using (abs_lt.mp hx).1.le
  have hhi : ⌊x / δ⌋ < (H : ℤ) := by
    apply Int.floor_lt.mpr
    change x / δ < (H : ℝ)
    exact (div_lt_iff₀ hδ).2 (abs_lt.mp hx).2
  push_cast
  omega

theorem eventually_centered_floor (x : ℝ) :
    ∀ᶠ j : ℕ in atTop,
      -(dyadicSize j : ℤ) ≤ 2 * ⌊x / weylMesh (dyadicSize j)⌋ ∧
      2 * ⌊x / weylMesh (dyadicSize j)⌋ < (dyadicSize j : ℤ) := by
  have hrad : Tendsto (fun j : ℕ => (4 * weylMesh 8) * (2 : ℝ)^j) atTop atTop :=
    Filter.Tendsto.const_mul_atTop
      (show 0 < 4 * weylMesh 8 by have := weylMesh_pos 8; positivity)
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [hrad.eventually (Filter.eventually_gt_atTop |x|)] with j hj
  have hx : |x| < ((4 * (2^j) * (2^j) : ℕ) : ℝ) * weylMesh (dyadicSize j) := by
    rwa [dyadic_radius]
  have h := floor_centered_of_radius (4 * (2^j) * (2^j))
    (weylMesh (dyadicSize j)) x (weylMesh_pos (dyadicSize j)) hx
  have hN : dyadicSize j = 2 * (4 * (2^j) * (2^j)) := by unfold dyadicSize; ring
  simpa only [← hN] using h

theorem cell_integral_zero_of_orthogonal
    (K : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)))
    (N : ℕ) [NeZero N] (hK : LinearMap.range (finiteL2Linear N) ≤ K)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (hf : f ∈ Kᗮ) (q : ℤ)
    (hq : -(N : ℤ) ≤ 2 * q ∧ 2 * q < (N : ℤ)) :
    ∫ x in meshCell (weylMesh N) q, f x = 0 := by
  classical
  have hs : finiteL2Linear N (EuclideanSpace.single (q : ZMod N) 1) =
      stepCell (weylMesh N) q := by
    simp [finiteL2Linear, finiteL2, EuclideanSpace.single_apply, centerRep_intCast q hq]
  have hm : stepCell (weylMesh N) q ∈ K := by
    rw [← hs]
    exact hK (LinearMap.mem_range_self _ _)
  have hi := Submodule.inner_right_of_mem_orthogonal hm hf
  rw [stepCell, L2.inner_indicatorConstLp_eq_inner_setIntegral ℂ] at hi
  simp only [RCLike.inner_apply', map_inv₀, Complex.conj_ofReal] at hi
  have ha : (Real.sqrt (weylMesh N) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.2 (weylMesh_pos N)))
  exact (mul_eq_zero.mp hi).resolve_left ha

def dyadicRange (j : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  LinearMap.range (finiteL2Linear (dyadicSize j))

def dyadicSpan : Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) := ⨆ j : ℕ, dyadicRange j

theorem dyadicSpan_orthogonal_eq_bot : dyadicSpanᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have hae : (⇑f) =ᵐ[volume] 0 := by
    apply ae_eq_zero_of_mesh_integrals
      (fun j => weylMesh_pos (dyadicSize j)) dyadic_mesh_tendsto
      ((Lp.memLp f).locallyIntegrable (by norm_num))
    intro x
    filter_upwards [eventually_centered_floor x] with j hj
    exact cell_integral_zero_of_orthogonal dyadicSpan (dyadicSize j)
      (le_iSup dyadicRange j) f hf _ hj
  have he : f = 0 := Lp.ext
    (hae.trans (Lp.coeFn_zero ℂ 2 (volume : Measure ℝ)).symm)
  simpa only [Submodule.mem_bot] using he

theorem dyadicSpan_dense : Dense (dyadicSpan : Set (Lp ℂ 2 (volume : Measure ℝ))) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr
    (Submodule.topologicalClosure_eq_top_iff.mpr dyadicSpan_orthogonal_eq_bot)

theorem finiteL2_range_refine (N r : ℕ) [NeZero N] [NeZero r] :
    LinearMap.range (finiteL2Linear N) ≤ LinearMap.range (finiteL2Linear (r * r * N)) := by
  rintro _ ⟨f, rfl⟩
  refine ⟨WithLp.toLp 2 (finiteRefine N r f), ?_⟩
  exact finiteL2_refine N r f

theorem finiteL2_range_congr (N M : ℕ) [NeZero N] [NeZero M] (h : N = M) :
    LinearMap.range (finiteL2Linear N) = LinearMap.range (finiteL2Linear M) := by
  subst M
  rfl

theorem dyadicRange_monotone : Monotone dyadicRange := by
  apply monotone_nat_of_le_succ
  intro j
  have hN : dyadicSize (j + 1) = 2 * 2 * dyadicSize j := by
    simp only [dyadicSize, pow_succ]
    ring
  unfold dyadicRange
  rw [finiteL2_range_congr _ _ hN]
  exact finiteL2_range_refine (dyadicSize j) 2

theorem dyadic_union_dense : Dense (⋃ j : ℕ,
    (dyadicRange j : Set (Lp ℂ 2 (volume : Measure ℝ)))) := by
  rw [← Submodule.coe_iSup_of_directed dyadicRange dyadicRange_monotone.directed_le]
  exact dyadicSpan_dense

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
