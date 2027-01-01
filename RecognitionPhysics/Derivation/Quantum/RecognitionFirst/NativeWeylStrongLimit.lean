import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeClockContinuum
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open MeasureTheory Filter RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl
open scoped Topology ComplexConjugate

def finiteShiftLinear (N : ℕ) [NeZero N] (m : ZMod N) :
    EuclideanSpace ℂ (ZMod N) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N) where
  toFun f := WithLp.toLp 2 (shiftBy m f)
  map_add' f g := by ext k; rfl
  map_smul' c f := by ext k; rfl

def finiteShiftIsometry (N : ℕ) [NeZero N] (m : ZMod N) :
    EuclideanSpace ℂ (ZMod N) →ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod N) :=
  (finiteShiftLinear N m).isometryOfInner (by
    intro f g
    simpa only [finiteShiftLinear, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, RCLike.inner_apply', pairing] using shift_pairing m f g)

def finiteInclusion (N : ℕ) [NeZero N] : EuclideanSpace ℂ (ZMod N) →L[ℂ] ContinuumH :=
  (finiteL2Isometry N).toContinuousLinearMap

theorem finiteInclusion_adjoint_self (N : ℕ) [NeZero N]
    (f : EuclideanSpace ℂ (ZMod N)) :
    (finiteInclusion N).adjoint (finiteInclusion N f) = f := by
  have he := (finiteInclusion N).norm_map_iff_adjoint_comp_self.mp (finiteL2Isometry N).norm_map
  exact congrArg (fun A : EuclideanSpace ℂ (ZMod N) →L[ℂ] EuclideanSpace ℂ (ZMod N) => A f) he

def nativeShiftAtSize (N : ℕ) [NeZero N] (u : ℝ) : ContinuumH →L[ℂ] ContinuumH :=
  (finiteInclusion N).comp
    ((finiteShiftIsometry N (⌊u / weylMesh N⌋ : ZMod N)).toContinuousLinearMap.comp
      (finiteInclusion N).adjoint)

theorem nativeShiftAtSize_finite (N : ℕ) [NeZero N] (u : ℝ) (f : ZMod N → ℂ) :
    nativeShiftAtSize N u (finiteL2 N f) =
      finiteL2 N (shiftBy (⌊u / weylMesh N⌋ : ZMod N) f) := by
  change finiteInclusion N
    (finiteShiftIsometry N (⌊u / weylMesh N⌋ : ZMod N)
      ((finiteInclusion N).adjoint (finiteInclusion N (WithLp.toLp 2 f)))) = _
  rw [finiteInclusion_adjoint_self]
  rfl

theorem nativeShiftAtSize_norm_le (N : ℕ) [NeZero N] (u : ℝ) (f : ContinuumH) :
    ‖nativeShiftAtSize N u f‖ ≤ ‖f‖ := by
  change ‖finiteL2Isometry N (finiteShiftIsometry N _ ((finiteInclusion N).adjoint f))‖ ≤ _
  rw [LinearIsometry.norm_map, LinearIsometry.norm_map]
  calc
    _ ≤ ‖(finiteInclusion N).adjoint‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖finiteInclusion N‖ * ‖f‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
    _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
      (finiteL2Isometry N).norm_toContinuousLinearMap_le (norm_nonneg _)
    _ = _ := one_mul _

theorem nativeShiftAtSize_congr (N M : ℕ) [NeZero N] [NeZero M] (h : N = M) (u : ℝ) :
    nativeShiftAtSize N u = nativeShiftAtSize M u := by subst M; rfl

theorem dyadicSize_add (j k : ℕ) :
    dyadicSize (j + k) = (2^j) * (2^j) * dyadicSize k := by
  unfold dyadicSize
  rw [pow_add]
  ring

theorem nativeShiftAtSize_tendsto_finite (u : ℝ) (k : ℕ)
    (f : ZMod (dyadicSize k) → ℂ) :
    Tendsto (fun j => nativeShiftAtSize (dyadicSize j) u (finiteL2 (dyadicSize k) f))
      atTop (𝓝 (translation u (finiteL2 (dyadicSize k) f))) := by
  apply (tendsto_add_atTop_iff_nat k).mp
  have ht := native_shift_tendsto_on_finite (dyadicSize k) u f
  apply ht.congr
  intro j
  rw [nativeShiftAtSize_congr _ _ (dyadicSize_add j k)]
  rw [← finiteL2_refine (dyadicSize k) (2^j) f, nativeShiftAtSize_finite]

theorem tendsto_of_dense_of_contractions {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {s : Set E} (hs : Dense s) (A : ℕ → E →L[ℂ] F) (T : E →L[ℂ] F)
    (hA : ∀ n x, ‖A n x‖ ≤ ‖x‖) (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    (hconv : ∀ y ∈ s, Tendsto (fun n => A n y) atTop (𝓝 (T y))) (x : E) :
    Tendsto (fun n => A n x) atTop (𝓝 (T x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := hs.exists_dist_lt x (show 0 < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hconv y hy) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hAn : dist (A n x) (A n y) ≤ dist x y := by
    simpa only [dist_eq_norm, map_sub] using hA n (x - y)
  have hTy : dist (T y) (T x) ≤ dist x y := by
    simpa only [dist_eq_norm, map_sub, norm_sub_rev] using hT (y - x)
  have hmid := hN n hn
  have htri := dist_triangle4 (A n x) (A n y) (T y) (T x)
  linarith

theorem nativeShiftAtSize_tendsto (u : ℝ) (f : ContinuumH) :
    Tendsto (fun j => nativeShiftAtSize (dyadicSize j) u f) atTop (𝓝 (translation u f)) := by
  apply tendsto_of_dense_of_contractions dyadic_union_dense
    (fun j => nativeShiftAtSize (dyadicSize j) u) (translation u).toContinuousLinearMap
    (fun j g => nativeShiftAtSize_norm_le _ u g) (fun g => ((translation u).norm_map g).le)
  intro y hy
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
  change y ∈ LinearMap.range (finiteL2Linear (dyadicSize k)) at hk
  obtain ⟨g, rfl⟩ := hk
  exact nativeShiftAtSize_tendsto_finite u k g

theorem modulation_ae (v : ℝ) (f : ContinuumH) :
    (⇑(modulation v f)) =ᵐ[volume] (fun x => modulationPhase v x * f x) :=
  phaseMultiplier_ae _ _ _ f

theorem modulationPhase_mul_sub (v u x : ℝ) :
    modulationPhase v u * modulationPhase v (x - u) = modulationPhase v x := by
  unfold modulationPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuum_weyl (u v : ℝ) (f : ContinuumH) :
    modulation v (translation u f) =
      modulationPhase v u • translation u (modulation v f) := by
  apply Lp.ext
  have hp := (measurePreserving_sub_right volume u).quasiMeasurePreserving.ae_eq_comp
    (modulation_ae v f)
  filter_upwards [modulation_ae v (translation u f), translation_ae u f,
    Lp.coeFn_smul (modulationPhase v u) (translation u (modulation v f)),
    translation_ae u (modulation v f), hp] with x hm ht hs htm hp
  simp only [Function.comp_def] at hp
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hm, ht, hs, htm, hp, ← mul_assoc, modulationPhase_mul_sub]

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
