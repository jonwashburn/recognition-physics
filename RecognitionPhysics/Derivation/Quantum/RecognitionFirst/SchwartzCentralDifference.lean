import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePositionGenerator
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzSelfAdjointMomentum

noncomputable section

namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement

open MeasureTheory Filter FourierTransform RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators
open scoped Topology

def translateSchwartz (u : ℝ) : Domain →L[ℂ] Domain :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (Function.HasTemperateGrowth.id'.add (Function.HasTemperateGrowth.const u))
    (isometry_add_right u).antilipschitz

@[simp] theorem translateSchwartz_apply (u : ℝ) (f : Domain) (x : ℝ) :
    translateSchwartz u f x = f (x + u) := rfl

def centralDifferenceSchwartz (δ : ℝ) (f : Domain) : Domain :=
  (((2 * δ)⁻¹ : ℝ) : ℂ) • (translateSchwartz δ f - translateSchwartz (-δ) f)

@[simp] theorem centralDifferenceSchwartz_apply (δ : ℝ) (f : Domain) (x : ℝ) :
    centralDifferenceSchwartz δ f x =
      (((2 * δ)⁻¹ : ℝ) : ℂ) * (f (x + δ) - f (x - δ)) := by
  change (((2 * δ)⁻¹ : ℝ) : ℂ) * (f (x + δ) - f (x + -δ)) = _
  rw [sub_eq_add_neg x δ]

theorem fourier_translateSchwartz (u : ℝ) (f : Domain) (ξ : ℝ) :
    schwartzFourier (translateSchwartz u f) ξ =
      Complex.exp ((2 * Real.pi * u * ξ : ℝ) * Complex.I) * schwartzFourier f ξ := by
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right
    Real.fourierChar volume (innerₗ ℝ) (f : ℝ → ℂ) u) ξ
  change (𝓕 (translateSchwartz u f) : Domain) ξ = _
  change (VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
    ((f : ℝ → ℂ) ∘ (fun x : ℝ => x + u))) ξ = _
  rw [h]
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
    innerₗ_apply_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
  congr 2
  push_cast
  ring

theorem schwartzFourier_deriv (f : Domain) (ξ : ℝ) :
    schwartzFourier (SchwartzMap.derivCLM ℂ f) ξ =
      (2 * Real.pi * Complex.I * (ξ : ℂ)) * schwartzFourier f ξ := by
  have h := congrFun (Real.fourier_deriv f.integrable f.differentiable
    (SchwartzMap.derivCLM ℂ f).integrable) ξ
  exact h

theorem central_sine_sinc (δ ξ : ℝ) (hδ : δ ≠ 0) :
    (((2 * δ)⁻¹ : ℝ) : ℂ) *
      (Complex.exp ((2 * Real.pi * δ * ξ : ℝ) * Complex.I) -
       Complex.exp ((2 * Real.pi * (-δ) * ξ : ℝ) * Complex.I)) =
      (Real.sinc (2 * Real.pi * δ * ξ) : ℂ) * (2 * Real.pi * Complex.I * (ξ : ℂ)) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  have ht : 2 * Real.pi * δ * ξ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hδ) hξ
  have hn : ((2 * Real.pi * (-δ) * ξ : ℝ) : ℂ) = -((2 * Real.pi * δ * ξ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hn, Complex.exp_mul_I, ← Complex.cos_sub_sin_I, Real.sinc_of_ne_zero ht]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
  have hx : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
  field_simp [hp, hd, hx]
  ring

theorem fourier_centralDifferenceSchwartz (δ : ℝ) (hδ : δ ≠ 0)
    (f : Domain) (ξ : ℝ) :
    schwartzFourier (centralDifferenceSchwartz δ f) ξ =
      (Real.sinc (2 * Real.pi * δ * ξ) : ℂ) *
        schwartzFourier (SchwartzMap.derivCLM ℂ f) ξ := by
  rw [centralDifferenceSchwartz, map_smul, map_sub]
  simp only [SchwartzMap.smul_apply, SchwartzMap.sub_apply, smul_eq_mul,
    fourier_translateSchwartz, schwartzFourier_deriv]
  rw [← sub_mul, ← mul_assoc, central_sine_sinc δ ξ hδ, mul_assoc]

def frequencySinc (j : ℕ) (ξ : ℝ) : ℂ :=
  (Real.sinc (2 * Real.pi * weylMesh (dyadicSize j) * ξ) : ℂ)

theorem frequencySinc_measurable (j : ℕ) :
    AEStronglyMeasurable (frequencySinc j) volume := by
  have h : Continuous (frequencySinc j) := by unfold frequencySinc; fun_prop
  exact h.aestronglyMeasurable

theorem frequencySinc_bound (j : ℕ) : ∀ᵐ ξ ∂volume, ‖frequencySinc j ξ‖ ≤ 1 := by
  apply Eventually.of_forall
  intro ξ
  simpa only [frequencySinc, Complex.norm_real, Real.norm_eq_abs] using
    Real.abs_sinc_le_one (2 * Real.pi * weylMesh (dyadicSize j) * ξ)

def frequencySincMultiplier (j : ℕ) : ContinuumH →L[ℂ] ContinuumH :=
  phaseMultiplier (frequencySinc j) (frequencySinc_measurable j) (frequencySinc_bound j)

theorem frequencySincMultiplier_tendsto (f : ContinuumH) :
    Tendsto (fun j => frequencySincMultiplier j f) atTop (𝓝 f) := by
  have hlim : ∀ᵐ ξ ∂volume, Tendsto (fun j => frequencySinc j ξ) atTop (𝓝 (1 : ℂ)) := by
    apply Eventually.of_forall
    intro ξ
    have ht : Tendsto (fun j => 2 * Real.pi * weylMesh (dyadicSize j) * ξ) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using
        ((tendsto_const_nhds.mul dyadic_mesh_tendsto).mul_const ξ)
    exact Complex.continuous_ofReal.tendsto (1 : ℝ) |>.comp
      (by simpa only [Real.sinc_zero] using Real.continuous_sinc.tendsto 0 |>.comp ht)
  have ht := phaseMultiplier_tendsto frequencySinc_measurable
    (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (1 : ℂ)) volume)
    frequencySinc_bound (Eventually.of_forall (fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le)) hlim f
  have he : phaseMultiplier (fun _ : ℝ => (1 : ℂ)) aestronglyMeasurable_const
      (Eventually.of_forall (fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le)) f = f := by
    apply Lp.ext
    simpa only [one_mul] using phaseMultiplier_ae (fun _ : ℝ => (1 : ℂ))
      aestronglyMeasurable_const _ f
  simpa only [he] using ht

theorem fourier_centralDifference_inclusion (j : ℕ) (f : Domain) :
    hilbertFourier (inclusion (centralDifferenceSchwartz (weylMesh (dyadicSize j)) f)) =
      frequencySincMultiplier j (hilbertFourier (inclusion (SchwartzMap.derivCLM ℂ f))) := by
  rw [fourier_inclusion, fourier_inclusion]
  apply Lp.ext
  filter_upwards [(schwartzFourier (centralDifferenceSchwartz (weylMesh (dyadicSize j)) f)).coeFn_toLp 2 volume,
    (schwartzFourier (SchwartzMap.derivCLM ℂ f)).coeFn_toLp 2 volume,
    phaseMultiplier_ae (frequencySinc j) (frequencySinc_measurable j) (frequencySinc_bound j)
      (inclusion (schwartzFourier (SchwartzMap.derivCLM ℂ f)))] with ξ hc hd hm
  change (inclusion (schwartzFourier (centralDifferenceSchwartz (weylMesh (dyadicSize j)) f))) ξ = _ at hc
  change (inclusion (schwartzFourier (SchwartzMap.derivCLM ℂ f))) ξ = _ at hd
  change (frequencySincMultiplier j (inclusion (schwartzFourier (SchwartzMap.derivCLM ℂ f)))) ξ = _ at hm
  rw [hc, hm, hd, fourier_centralDifferenceSchwartz _ (weylMesh_pos _).ne']
  rfl

theorem centralDifference_schwartz_tendsto (f : Domain) :
    Tendsto (fun j => inclusion (centralDifferenceSchwartz (weylMesh (dyadicSize j)) f))
      atTop (𝓝 (inclusion (SchwartzMap.derivCLM ℂ f))) := by
  have ht := frequencySincMultiplier_tendsto (hilbertFourier (inclusion (SchwartzMap.derivCLM ℂ f)))
  simp_rw [← fourier_centralDifference_inclusion] at ht
  have hi := hilbertFourier.symm.continuous.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using hi

theorem translateSchwartz_inclusion (u : ℝ) (f : Domain) :
    inclusion (translateSchwartz u f) = translation (-u) (inclusion f) := by
  apply Lp.ext
  have hp := (measurePreserving_sub_right volume (-u)).quasiMeasurePreserving.ae_eq_comp
    (f.coeFn_toLp 2 volume)
  filter_upwards [(translateSchwartz u f).coeFn_toLp 2 volume,
    translation_ae (-u) (inclusion f), hp] with x hf ht hp
  change (inclusion (translateSchwartz u f)) x = translateSchwartz u f x at hf
  change (inclusion f) (x - -u) = f (x - -u) at hp
  rw [hf, ht, hp, translateSchwartz_apply, sub_neg_eq_add]

def centralDifference (δ : ℝ) : ContinuumH →L[ℂ] ContinuumH :=
  (((2 * δ)⁻¹ : ℝ) : ℂ) •
    ((translation (-δ)).toContinuousLinearMap - (translation δ).toContinuousLinearMap)

theorem centralDifference_inclusion (δ : ℝ) (f : Domain) :
    centralDifference δ (inclusion f) = inclusion (centralDifferenceSchwartz δ f) := by
  rw [centralDifferenceSchwartz, map_smul, map_sub,
    translateSchwartz_inclusion, translateSchwartz_inclusion, neg_neg]
  rfl

theorem centralDifference_tendsto (f : Domain) :
    Tendsto (fun j => centralDifference (weylMesh (dyadicSize j)) (inclusion f)) atTop
      (𝓝 (inclusion (SchwartzMap.derivCLM ℂ f))) := by
  simpa only [centralDifference_inclusion] using centralDifference_schwartz_tendsto f

theorem projected_central_momentum_tendsto (action : ℝ) (f : Domain) :
    Tendsto (fun j => (-Complex.I * (action : ℂ)) •
      dyadicProjection j (centralDifference (weylMesh (dyadicSize j)) (inclusion f)))
      atTop (𝓝 (inclusion (momentum action f))) := by
  have ht := (dyadicProjection_of_tendsto (centralDifference_tendsto f)).const_smul
    (-Complex.I * (action : ℂ))
  simpa only [momentum, ContinuousLinearMap.smul_apply, map_smul] using ht

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
