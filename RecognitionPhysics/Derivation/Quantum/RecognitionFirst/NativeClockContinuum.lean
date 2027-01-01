import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeShiftContinuum
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.WeylFiniteProjection
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Floor

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open MeasureTheory Filter RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl
open scoped Topology ENNReal

def phaseMultiplier (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hb : ∀ᵐ x ∂volume, ‖m x‖ ≤ 1) : ContinuumH →L[ℂ] ContinuumH :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL volume ∞ 2 2
    ((memLp_top_of_bound hm 1 hb).toLp m)

theorem phaseMultiplier_ae (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hb : ∀ᵐ x ∂volume, ‖m x‖ ≤ 1) (f : ContinuumH) :
    (⇑(phaseMultiplier m hm hb f)) =ᵐ[volume] (fun x => m x * f x) := by
  filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2)
    ((memLp_top_of_bound hm 1 hb).toLp m) f,
    (memLp_top_of_bound hm 1 hb).coeFn_toLp] with x hx hy
  simpa only [phaseMultiplier, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.mul_apply', hy] using hx

theorem phaseMultiplier_norm_le (m : ℝ → ℂ) (hm : AEStronglyMeasurable m volume)
    (hb : ∀ᵐ x ∂volume, ‖m x‖ ≤ 1) (f : ContinuumH) :
    ‖phaseMultiplier m hm hb f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [phaseMultiplier_ae m hm hb f, hb] with x hx hm
  rw [hx, norm_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (norm_nonneg (f x))

theorem continuum_norm_sq_integral (f : ContinuumH) :
    ‖f‖^2 = ∫ x : ℝ, ‖f x‖^2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem phaseMultiplier_tendsto {m : ℕ → ℝ → ℂ} {m₀ : ℝ → ℂ}
    (hm : ∀ j, AEStronglyMeasurable (m j) volume)
    (hm₀ : AEStronglyMeasurable m₀ volume)
    (hb : ∀ j, ∀ᵐ x ∂volume, ‖m j x‖ ≤ 1)
    (hb₀ : ∀ᵐ x ∂volume, ‖m₀ x‖ ≤ 1)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun j => m j x) atTop (𝓝 (m₀ x)))
    (f : ContinuumH) :
    Tendsto (fun j => phaseMultiplier (m j) (hm j) (hb j) f) atTop
      (𝓝 (phaseMultiplier m₀ hm₀ hb₀ f)) := by
  let F : ℕ → ℝ → ℝ := fun j x => ‖(m j x - m₀ x) * f x‖^2
  have hFm (j : ℕ) : AEStronglyMeasurable (F j) volume :=
    (((hm j).sub hm₀).mul (Lp.aestronglyMeasurable f)).norm.pow 2
  have hFi : Integrable (fun x : ℝ => 4 * ‖f x‖^2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).const_mul 4
  have hFb (j : ℕ) : ∀ᵐ x ∂volume, ‖F j x‖ ≤ 4 * ‖f x‖^2 := by
    filter_upwards [hb j, hb₀] with x hx hy
    have ht : ‖m j x - m₀ x‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
    dsimp [F]
    rw [abs_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hs := pow_le_pow_left₀ (norm_nonneg _) ht 2
    nlinarith [sq_nonneg ‖f x‖]
  have hFl : ∀ᵐ x ∂volume, Tendsto (fun j => F j x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hlim] with x hx
    simpa only [F, sub_self, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
      ((hx.sub (tendsto_const_nhds (x := m₀ x))).mul
        (tendsto_const_nhds (x := f x))).norm.pow 2
  have hi := tendsto_integral_of_dominated_convergence (f := fun _ : ℝ => (0 : ℝ))
    (fun x : ℝ => 4 * ‖f x‖^2) hFm hFi hFb hFl
  have he (j : ℕ) :
      ‖phaseMultiplier (m j) (hm j) (hb j) f - phaseMultiplier m₀ hm₀ hb₀ f‖^2 =
        ∫ x : ℝ, F j x := by
    rw [continuum_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (phaseMultiplier (m j) (hm j) (hb j) f)
      (phaseMultiplier m₀ hm₀ hb₀ f), phaseMultiplier_ae (m j) (hm j) (hb j) f,
      phaseMultiplier_ae m₀ hm₀ hb₀ f] with x hx hy hz
    simp only [Pi.sub_apply, hy, hz] at hx
    rw [hx, ← sub_mul]
  have hn : Tendsto (fun j => ‖phaseMultiplier (m j) (hm j) (hb j) f -
      phaseMultiplier m₀ hm₀ hb₀ f‖) atTop (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).comp (by simpa only [integral_zero] using hi)
    simpa only [Function.comp_def, ← he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs
  exact (tendsto_iff_norm_sub_tendsto_zero).2 hn

theorem finiteStep_clock (N : ℕ) [NeZero N] (n : ℤ)
    (f : ZMod N → ℂ) (x : ℝ) :
    finiteStep N (clockBy (n : ZMod N) f) x =
      ZMod.stdAddChar ((n * ⌊x / weylMesh N⌋ : ℤ) : ZMod N) * finiteStep N f x := by
  unfold finiteStep stepFunction centerLift
  split_ifs
  · simp only [clockBy, Int.cast_mul]
    ring
  · simp

theorem weylMesh_sq (N : ℕ) : (weylMesh N)^2 = (N : ℝ)⁻¹ := by
  rw [weylMesh, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

def nativePhase (N : ℕ) [NeZero N] (n : ℤ) (x : ℝ) : ℂ :=
  ZMod.stdAddChar ((n * ⌊x / weylMesh N⌋ : ℤ) : ZMod N)

theorem nativePhase_measurable (N : ℕ) [NeZero N] (n : ℤ) :
    AEStronglyMeasurable (nativePhase N n) volume := by
  have hg : Measurable (fun z : ℤ => ZMod.stdAddChar ((n * z : ℤ) : ZMod N)) :=
    measurable_of_countable _
  exact (hg.comp (by fun_prop)).aestronglyMeasurable

theorem nativePhase_norm (N : ℕ) [NeZero N] (n : ℤ) (x : ℝ) :
    ‖nativePhase N n x‖ = 1 := by
  simp only [nativePhase, ZMod.stdAddChar_apply, Circle.norm_coe]

theorem nativePhase_exponential (N : ℕ) [NeZero N] (n : ℤ) (x : ℝ) :
    nativePhase N n x = Complex.exp (Complex.I *
      ((2 * Real.pi * ((n : ℝ) * weylMesh N) *
        ((⌊x / weylMesh N⌋ : ℝ) * weylMesh N) : ℝ) : ℂ)) := by
  rw [nativePhase, ZMod.stdAddChar_coe]
  congr 1
  have hr : 2 * Real.pi * ((n : ℝ) * weylMesh N) *
      ((⌊x / weylMesh N⌋ : ℝ) * weylMesh N) =
      2 * Real.pi * n * ⌊x / weylMesh N⌋ / N := by
    calc
      _ = (2 * Real.pi * n * ⌊x / weylMesh N⌋) * (weylMesh N)^2 := by ring
      _ = _ := by rw [weylMesh_sq]; ring
  rw [hr]
  push_cast
  ring

def modulationPhase (v x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * v * x : ℝ) : ℂ))

theorem modulationPhase_measurable (v : ℝ) :
    AEStronglyMeasurable (modulationPhase v) volume := by
  have h : Continuous (modulationPhase v) := by unfold modulationPhase; fun_prop
  exact h.aestronglyMeasurable

theorem modulationPhase_norm (v x : ℝ) : ‖modulationPhase v x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

def modulation (v : ℝ) : ContinuumH →L[ℂ] ContinuumH :=
  phaseMultiplier (modulationPhase v) (modulationPhase_measurable v)
    (Eventually.of_forall (fun x => (modulationPhase_norm v x).le))

theorem nativePhase_tendsto (v x : ℝ) :
    Tendsto (fun j => nativePhase (dyadicSize j)
      ⌊v / weylMesh (dyadicSize j)⌋ x) atTop (𝓝 (modulationPhase v x)) := by
  simp_rw [nativePhase_exponential]
  have hv := rounded_mesh_tendsto (fun j => weylMesh_pos (dyadicSize j)) dyadic_mesh_tendsto v
  have hx := rounded_mesh_tendsto (fun j => weylMesh_pos (dyadicSize j)) dyadic_mesh_tendsto x
  exact Complex.continuous_exp.tendsto _ |>.comp
    (tendsto_const_nhds.mul (Complex.continuous_ofReal.tendsto _ |>.comp
      ((tendsto_const_nhds.mul hv).mul hx)))

def nativeClockMultiplier (j : ℕ) (v : ℝ) : ContinuumH →L[ℂ] ContinuumH :=
  phaseMultiplier (nativePhase (dyadicSize j) ⌊v / weylMesh (dyadicSize j)⌋)
    (nativePhase_measurable _ _)
    (Eventually.of_forall (fun x => (nativePhase_norm _ _ x).le))

theorem nativeClockMultiplier_tendsto (v : ℝ) (f : ContinuumH) :
    Tendsto (fun j => nativeClockMultiplier j v f) atTop (𝓝 (modulation v f)) := by
  apply phaseMultiplier_tendsto
  exact Eventually.of_forall (nativePhase_tendsto v)

theorem nativeClockMultiplier_finite (j : ℕ) (v : ℝ) (f : ZMod (dyadicSize j) → ℂ) :
    nativeClockMultiplier j v (finiteL2 (dyadicSize j) f) =
      finiteL2 (dyadicSize j) (clockBy (⌊v / weylMesh (dyadicSize j)⌋ : ZMod (dyadicSize j)) f) := by
  apply Lp.ext
  filter_upwards [phaseMultiplier_ae
    (nativePhase (dyadicSize j) ⌊v / weylMesh (dyadicSize j)⌋)
    (nativePhase_measurable _ _)
    (Eventually.of_forall (fun x => (nativePhase_norm _ _ x).le)) (finiteL2 (dyadicSize j) f),
    finiteL2_ae_finiteStep (dyadicSize j) f,
    finiteL2_ae_finiteStep (dyadicSize j)
      (clockBy (⌊v / weylMesh (dyadicSize j)⌋ : ZMod (dyadicSize j)) f)] with x hx hf hc
  change (phaseMultiplier _ _ _ (finiteL2 (dyadicSize j) f)) x = _
  rw [hx, hf, hc, finiteStep_clock]
  rfl

def nativeClockExtension (j : ℕ) (v : ℝ) : ContinuumH →L[ℂ] ContinuumH :=
  (nativeClockMultiplier j v).comp (dyadicProjection j)

theorem nativeClockExtension_finite (j : ℕ) (v : ℝ) (f : ZMod (dyadicSize j) → ℂ) :
    nativeClockExtension j v (finiteL2 (dyadicSize j) f) =
      finiteL2 (dyadicSize j) (clockBy (⌊v / weylMesh (dyadicSize j)⌋ : ZMod (dyadicSize j)) f) := by
  rw [nativeClockExtension, ContinuousLinearMap.comp_apply, dyadicProjection_finiteL2]
  exact nativeClockMultiplier_finite j v f

theorem nativeClockExtension_tendsto (v : ℝ) (f : ContinuumH) :
    Tendsto (fun j => nativeClockExtension j v f) atTop (𝓝 (modulation v f)) := by
  change Tendsto (fun j => nativeClockMultiplier j v (dyadicProjection j f))
    atTop (𝓝 (modulation v f))
  apply projected_tendsto (fun j => nativeClockMultiplier j v) f (modulation v f)
  · intro j g
    exact phaseMultiplier_norm_le _ _ _ g
  · exact nativeClockMultiplier_tendsto v f

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
