import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeWeylStrongLimit
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzSelfAdjointPosition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open MeasureTheory Filter RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeFiniteWeyl
open scoped Topology

def cellAnchor (j : ℕ) (x : ℝ) : ℝ :=
  (⌊x / weylMesh (dyadicSize j)⌋ : ℝ) * weylMesh (dyadicSize j)

theorem cellAnchor_error (j : ℕ) (x : ℝ) :
    |cellAnchor j x - x| ≤ weylMesh (dyadicSize j) := by
  have h₀ := Int.sub_floor_div_mul_nonneg x (weylMesh_pos (dyadicSize j))
  have h₁ := Int.sub_floor_div_mul_lt x (weylMesh_pos (dyadicSize j))
  unfold cellAnchor
  rw [abs_sub_comm, abs_of_nonneg h₀]
  exact h₁.le

theorem cellAnchor_tendsto (x : ℝ) :
    Tendsto (fun j => cellAnchor j x) atTop (𝓝 x) :=
  rounded_mesh_tendsto (fun j => weylMesh_pos (dyadicSize j)) dyadic_mesh_tendsto x

def clockAngle (j : ℕ) (x : ℝ) : ℝ :=
  2 * Real.pi * weylMesh (dyadicSize j) * cellAnchor j x

def sincPhase (j : ℕ) (x : ℝ) : ℂ := (Real.sinc (clockAngle j x) : ℂ)
def sinePhase (j : ℕ) (x : ℝ) : ℂ := (Real.sin (clockAngle j x) : ℂ)

theorem sincPhase_measurable (j : ℕ) : AEStronglyMeasurable (sincPhase j) volume := by
  have h : Measurable (sincPhase j) := by unfold sincPhase clockAngle cellAnchor; fun_prop
  exact h.aestronglyMeasurable

theorem sinePhase_measurable (j : ℕ) : AEStronglyMeasurable (sinePhase j) volume := by
  have h : Measurable (sinePhase j) := by unfold sinePhase clockAngle cellAnchor; fun_prop
  exact h.aestronglyMeasurable

theorem sincPhase_bound (j : ℕ) : ∀ᵐ x ∂volume, ‖sincPhase j x‖ ≤ 1 := by
  apply Eventually.of_forall
  intro x
  simpa only [sincPhase, Complex.norm_real, Real.norm_eq_abs] using Real.abs_sinc_le_one (clockAngle j x)

theorem sinePhase_bound (j : ℕ) : ∀ᵐ x ∂volume, ‖sinePhase j x‖ ≤ 1 := by
  apply Eventually.of_forall
  intro x
  simpa only [sinePhase, Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (clockAngle j x)

def sincMultiplier (j : ℕ) : ContinuumH →L[ℂ] ContinuumH :=
  phaseMultiplier (sincPhase j) (sincPhase_measurable j) (sincPhase_bound j)

def positionMultiplier (j : ℕ) : ContinuumH →L[ℂ] ContinuumH :=
  (((2 * Real.pi * weylMesh (dyadicSize j))⁻¹ : ℝ) : ℂ) •
    phaseMultiplier (sinePhase j) (sinePhase_measurable j) (sinePhase_bound j)

theorem sincMultiplier_tendsto (f : ContinuumH) :
    Tendsto (fun j => sincMultiplier j f) atTop (𝓝 f) := by
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun j => sincPhase j x) atTop (𝓝 (1 : ℂ)) := by
    apply Eventually.of_forall
    intro x
    have ht : Tendsto (fun j => clockAngle j x) atTop (𝓝 0) := by
      simpa only [clockAngle, mul_zero, zero_mul] using
        ((tendsto_const_nhds.mul dyadic_mesh_tendsto).mul (cellAnchor_tendsto x))
    have hs := Complex.continuous_ofReal.tendsto (1 : ℝ) |>.comp
      (by simpa only [Real.sinc_zero] using Real.continuous_sinc.tendsto 0 |>.comp ht)
    exact hs
  have ht := phaseMultiplier_tendsto sincPhase_measurable
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (1 : ℂ)) volume)
    sincPhase_bound (Eventually.of_forall (fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le)) hlim f
  have he : phaseMultiplier (fun _ : ℝ => (1 : ℂ)) aestronglyMeasurable_const
      (Eventually.of_forall (fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le)) f = f := by
    apply Lp.ext
    simpa only [one_mul] using phaseMultiplier_ae (fun _ : ℝ => (1 : ℂ))
      aestronglyMeasurable_const _ f
  simpa only [he] using ht

theorem sine_quotient_eq_anchor_sinc (j : ℕ) (x : ℝ) :
    (2 * Real.pi * weylMesh (dyadicSize j))⁻¹ * Real.sin (clockAngle j x) =
      cellAnchor j x * Real.sinc (clockAngle j x) := by
  have hδ : 2 * Real.pi * weylMesh (dyadicSize j) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (ne_of_gt (weylMesh_pos _))
  by_cases hx : cellAnchor j x = 0
  · simp [clockAngle, hx]
  · rw [Real.sinc_of_ne_zero (show clockAngle j x ≠ 0 from mul_ne_zero hδ hx)]
    unfold clockAngle
    field_simp

theorem positionMultiplier_ae (j : ℕ) (f : ContinuumH) :
    (⇑(positionMultiplier j f)) =ᵐ[volume]
      (fun x => ((cellAnchor j x * Real.sinc (clockAngle j x) : ℝ) : ℂ) * f x) := by
  filter_upwards [Lp.coeFn_smul
    (((2 * Real.pi * weylMesh (dyadicSize j))⁻¹ : ℝ) : ℂ)
    (phaseMultiplier (sinePhase j) (sinePhase_measurable j) (sinePhase_bound j) f),
    phaseMultiplier_ae (sinePhase j) (sinePhase_measurable j) (sinePhase_bound j) f] with x hs hp
  change ((((2 * Real.pi * weylMesh (dyadicSize j))⁻¹ : ℝ) : ℂ) •
    phaseMultiplier (sinePhase j) _ _ f) x = _
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hs, hp, ← mul_assoc]
  congr 1
  unfold sinePhase
  exact_mod_cast sine_quotient_eq_anchor_sinc j x

theorem positionMultiplier_error (j : ℕ) (f g : ContinuumH)
    (hg : (⇑g) =ᵐ[volume] (fun x => (x : ℂ) * f x)) :
    ‖positionMultiplier j f - sincMultiplier j g‖ ≤ weylMesh (dyadicSize j) * ‖f‖ := by
  have hn : ‖positionMultiplier j f - sincMultiplier j g‖ ≤
      ‖(weylMesh (dyadicSize j) : ℂ) • f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub (positionMultiplier j f) (sincMultiplier j g),
      positionMultiplier_ae j f,
      phaseMultiplier_ae (sincPhase j) (sincPhase_measurable j) (sincPhase_bound j) g,
      Lp.coeFn_smul (weylMesh (dyadicSize j) : ℂ) f, hg] with x hs hb ha hc hg
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hs hc
    change (sincMultiplier j g) x = sincPhase j x * g x at ha
    rw [hs, hb, ha, hg, hc]
    have he : ((cellAnchor j x * Real.sinc (clockAngle j x) : ℝ) : ℂ) * f x -
        sincPhase j x * ((x : ℂ) * f x) =
        ((cellAnchor j x - x : ℝ) : ℂ) * (Real.sinc (clockAngle j x) : ℂ) * f x := by
      unfold sincPhase
      push_cast
      ring
    rw [he, norm_mul, norm_mul, norm_mul]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (weylMesh_pos (dyadicSize j))]
    have hprod : |cellAnchor j x - x| * |Real.sinc (clockAngle j x)| ≤
        weylMesh (dyadicSize j) := by
      calc
        _ ≤ |cellAnchor j x - x| * 1 := mul_le_mul_of_nonneg_left
          (Real.abs_sinc_le_one _) (abs_nonneg _)
        _ ≤ _ := by simpa only [mul_one] using cellAnchor_error j x
    exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
  simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (weylMesh_pos (dyadicSize j))] using hn

theorem positionMultiplier_tendsto (f g : ContinuumH)
    (hg : (⇑g) =ᵐ[volume] (fun x => (x : ℂ) * f x)) :
    Tendsto (fun j => positionMultiplier j f) atTop (𝓝 g) := by
  have hdiff : Tendsto (fun j => positionMultiplier j f - sincMultiplier j g)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun j => positionMultiplier_error j f g hg)
      (by simpa using dyadic_mesh_tendsto.mul_const ‖f‖)
  have ht := hdiff.add (sincMultiplier_tendsto g)
  simpa only [sub_add_cancel, zero_add] using ht

theorem positionMultiplier_schwartz (f : RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.Domain) :
    Tendsto (fun j => positionMultiplier j (RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.inclusion f)) atTop
      (𝓝 (RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.inclusion (RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.position f))) := by
  apply positionMultiplier_tendsto
  filter_upwards [f.coeFn_toLp 2 volume,
    (RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.position f).coeFn_toLp 2 volume] with x hf hx
  change (RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.inclusion f) x = f x at hf
  change (RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.inclusion (RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.position f)) x =
    RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.position f x at hx
  rw [hx, hf, RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.position_apply]

theorem finiteInclusion_comp_adjoint_eq_projection (j : ℕ) (f : ContinuumH) :
    finiteInclusion (dyadicSize j) ((finiteInclusion (dyadicSize j)).adjoint f) =
      dyadicProjection j f := by
  symm
  change (dyadicRange j).starProjection f = _
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨(finiteInclusion (dyadicSize j)).adjoint f, rfl⟩
  · intro w hw
    change w ∈ LinearMap.range (finiteL2Linear (dyadicSize j)) at hw
    obtain ⟨v, rfl⟩ := hw
    let E := finiteInclusion (dyadicSize j)
    change inner ℂ (f - E (E.adjoint f)) (E v) = 0
    rw [inner_sub_left, ← E.adjoint_inner_left v f,
      ← E.adjoint_inner_left v (E (E.adjoint f))]
    change inner ℂ ((finiteInclusion (dyadicSize j)).adjoint f) v -
      inner ℂ ((finiteInclusion (dyadicSize j)).adjoint
        (finiteInclusion (dyadicSize j) ((finiteInclusion (dyadicSize j)).adjoint f))) v = 0
    rw [finiteInclusion_adjoint_self, sub_self]

theorem symmetric_commutes_projection (K : Submodule ℂ ContinuumH) [K.HasOrthogonalProjection]
    (B : ContinuumH →L[ℂ] ContinuumH) (hB : B.toLinearMap.IsSymmetric)
    (hK : ∀ w ∈ K, B w ∈ K) (f : ContinuumH) :
    B (K.starProjection f) = K.starProjection (B f) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact hK _ (K.starProjection_apply_mem f)
  · intro w hw
    rw [← B.map_sub]
    exact (hB (f - K.starProjection f) w).trans
      (Submodule.starProjection_inner_eq_zero (K := K) f (B w) (hK w hw))

theorem positionMultiplier_symmetric (j : ℕ) :
    (positionMultiplier j).toLinearMap.IsSymmetric := by
  intro f g
  simp only [ContinuousLinearMap.coe_coe, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [positionMultiplier_ae j f, positionMultiplier_ae j g] with x hf hg
  simp only [hf, hg, RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

def clockMultiplier (j : ℕ) (n : ℤ) : ContinuumH →L[ℂ] ContinuumH :=
  phaseMultiplier (nativePhase (dyadicSize j) n) (nativePhase_measurable _ _)
    (Eventually.of_forall (fun x => (nativePhase_norm _ _ x).le))

theorem clockMultiplier_finite (j : ℕ) (n : ℤ) (f : ZMod (dyadicSize j) → ℂ) :
    clockMultiplier j n (finiteL2 (dyadicSize j) f) =
      finiteL2 (dyadicSize j) (clockBy (n : ZMod (dyadicSize j)) f) := by
  apply Lp.ext
  filter_upwards [phaseMultiplier_ae (nativePhase (dyadicSize j) n)
    (nativePhase_measurable _ _) (Eventually.of_forall (fun x => (nativePhase_norm _ _ x).le))
    (finiteL2 (dyadicSize j) f), finiteL2_ae_finiteStep (dyadicSize j) f,
    finiteL2_ae_finiteStep (dyadicSize j) (clockBy (n : ZMod (dyadicSize j)) f)] with x hx hf hc
  change (phaseMultiplier _ _ _ (finiteL2 (dyadicSize j) f)) x = _
  rw [hx, hf, hc, finiteStep_clock]
  rfl

def positionClockScale (j : ℕ) : ℂ :=
  ((((4 * Real.pi * weylMesh (dyadicSize j)) : ℝ) : ℂ) * Complex.I)⁻¹

theorem nativePhase_eq_clockAngle (j : ℕ) (n : ℤ) (x : ℝ) :
    nativePhase (dyadicSize j) n x =
      Complex.exp ((n : ℂ) * (clockAngle j x : ℂ) * Complex.I) := by
  rw [nativePhase_exponential]
  congr 1
  unfold clockAngle cellAnchor
  push_cast
  ring

theorem clock_difference_scalar (j : ℕ) (x : ℝ) :
    positionClockScale j * (nativePhase (dyadicSize j) 1 x -
      nativePhase (dyadicSize j) (-1) x) =
      ((cellAnchor j x * Real.sinc (clockAngle j x) : ℝ) : ℂ) := by
  rw [← sine_quotient_eq_anchor_sinc]
  simp only [nativePhase_eq_clockAngle, Int.cast_one, Int.cast_neg,
    one_mul, neg_one_mul]
  rw [Complex.exp_mul_I, ← Complex.cos_sub_sin_I]
  rw [positionClockScale]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hδ : (weylMesh (dyadicSize j) : ℂ) ≠ 0 := by exact_mod_cast (weylMesh_pos (dyadicSize j)).ne'
  rw [← Complex.ofReal_sin]
  field_simp [hp, hδ, Complex.I_ne_zero]
  ring

theorem positionMultiplier_eq_clock_difference (j : ℕ) :
    positionMultiplier j = positionClockScale j • (clockMultiplier j 1 - clockMultiplier j (-1)) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  have h1 := phaseMultiplier_ae (nativePhase (dyadicSize j) 1)
    (nativePhase_measurable _ _) (Eventually.of_forall (fun x => (nativePhase_norm _ _ x).le)) f
  have hm := phaseMultiplier_ae (nativePhase (dyadicSize j) (-1))
    (nativePhase_measurable _ _) (Eventually.of_forall (fun x => (nativePhase_norm _ _ x).le)) f
  filter_upwards [positionMultiplier_ae j f, h1, hm,
    Lp.coeFn_smul (positionClockScale j) (clockMultiplier j 1 f - clockMultiplier j (-1) f),
    Lp.coeFn_sub (clockMultiplier j 1 f) (clockMultiplier j (-1) f)] with x hb h1 hm hs hd
  change (clockMultiplier j 1 f) x = _ at h1
  change (clockMultiplier j (-1) f) x = _ at hm
  change (positionMultiplier j f) x =
    (positionClockScale j • (clockMultiplier j 1 f - clockMultiplier j (-1) f)) x
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hs hd
  rw [hb, hs, hd, h1, hm, ← sub_mul, ← mul_assoc, clock_difference_scalar]

def finitePosition (j : ℕ) (f : ZMod (dyadicSize j) → ℂ) : ZMod (dyadicSize j) → ℂ :=
  positionClockScale j • (clockBy 1 f - clockBy (-1) f)

theorem positionMultiplier_finite (j : ℕ) (f : ZMod (dyadicSize j) → ℂ) :
    positionMultiplier j (finiteL2 (dyadicSize j) f) =
      finiteL2 (dyadicSize j) (finitePosition j f) := by
  rw [positionMultiplier_eq_clock_difference]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    clockMultiplier_finite, Int.cast_one, Int.cast_neg]
  change positionClockScale j •
    (finiteL2Isometry (dyadicSize j) (WithLp.toLp 2 (clockBy 1 f)) -
     finiteL2Isometry (dyadicSize j) (WithLp.toLp 2 (clockBy (-1) f))) =
    finiteL2Isometry (dyadicSize j)
      (positionClockScale j • (WithLp.toLp 2 (clockBy 1 f) - WithLp.toLp 2 (clockBy (-1) f)))
  rw [map_smul, map_sub]

theorem positionMultiplier_commutes_projection (j : ℕ) (f : ContinuumH) :
    positionMultiplier j (dyadicProjection j f) = dyadicProjection j (positionMultiplier j f) := by
  apply symmetric_commutes_projection (dyadicRange j) (positionMultiplier j)
    (positionMultiplier_symmetric j)
  intro w hw
  change w ∈ LinearMap.range (finiteL2Linear (dyadicSize j)) at hw
  obtain ⟨v, rfl⟩ := hw
  exact ⟨WithLp.toLp 2 (finitePosition j v), (positionMultiplier_finite j v).symm⟩

theorem dyadicProjection_of_tendsto {f : ℕ → ContinuumH} {g : ContinuumH}
    (hf : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun j => dyadicProjection j (f j)) atTop (𝓝 g) := by
  have hd : Tendsto (fun j => dyadicProjection j (f j) - dyadicProjection j g) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hb (j : ℕ) : ‖dyadicProjection j (f j) - dyadicProjection j g‖ ≤ ‖f j - g‖ := by
      rw [← map_sub]
      exact Submodule.norm_starProjection_apply_le (dyadicRange j) _
    exact squeeze_zero (fun _ => norm_nonneg _) hb (tendsto_iff_norm_sub_tendsto_zero.mp hf)
  simpa only [sub_add_cancel, zero_add] using hd.add (dyadicProjection_tendsto g)

theorem native_position_graph_tendsto (f g : ContinuumH)
    (hg : (⇑g) =ᵐ[volume] (fun x => (x : ℂ) * f x)) :
    Tendsto (fun j => (finiteL2 (dyadicSize j)
      ((finiteInclusion (dyadicSize j)).adjoint f),
      finiteL2 (dyadicSize j) (finitePosition j ((finiteInclusion (dyadicSize j)).adjoint f))))
      atTop (𝓝 (f, g)) := by
  have hfirst : Tendsto (fun j => finiteL2 (dyadicSize j)
      ((finiteInclusion (dyadicSize j)).adjoint f)) atTop (𝓝 f) := by
    change Tendsto (fun j => finiteInclusion (dyadicSize j)
      ((finiteInclusion (dyadicSize j)).adjoint f)) atTop (𝓝 f)
    simpa only [finiteInclusion_comp_adjoint_eq_projection] using dyadicProjection_tendsto f
  have hsecond := dyadicProjection_of_tendsto (positionMultiplier_tendsto f g hg)
  have he (j : ℕ) : finiteL2 (dyadicSize j)
      (finitePosition j ((finiteInclusion (dyadicSize j)).adjoint f)) =
      dyadicProjection j (positionMultiplier j f) := by
    rw [← positionMultiplier_finite]
    change positionMultiplier j (finiteInclusion (dyadicSize j)
      ((finiteInclusion (dyadicSize j)).adjoint f)) = _
    rw [finiteInclusion_comp_adjoint_eq_projection, positionMultiplier_commutes_projection]
  simp_rw [← he] at hsecond
  exact hfirst.prodMk_nhds hsecond

theorem native_position_graph_maximal (f : RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.maximalPosition.domain) :
    Tendsto (fun j => (finiteL2 (dyadicSize j)
      ((finiteInclusion (dyadicSize j)).adjoint (f : ContinuumH)),
      finiteL2 (dyadicSize j) (finitePosition j
        ((finiteInclusion (dyadicSize j)).adjoint (f : ContinuumH)))))
      atTop (𝓝 ((f : ContinuumH), RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.maximalPosition f)) :=
  native_position_graph_tendsto _ _ (RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators.adjoint_position_ae f)

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
