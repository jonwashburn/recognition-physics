import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylSpectralMeasure

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawWeylCovariance

open MeasureTheory NativePhotonPhysicalField NativePhotonExponentialVector
open NativePhotonGaussianEmbedding NativePhotonGaussianCharacter
open NativePhotonCharacterUniqueness NativePhotonRawOnFree NativePhotonRawPhaseWork
open NativePhotonWeylSourceConjugacy NativePhotonWeightedInsertion
open RecognitionPhysics.Cost.RawContactTail
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst
open GaussianExponentialKernel NativePhotonFiniteWeyl
open NativePhotonExponentialTotality
open scoped InnerProductSpace ENNReal ComplexConjugate

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

variable {CE : ℝ} (hCE : 0 ≤ CE)

def domainWeyl (z : Sector 1) : (freeEnergy hCE).domain →ₗ[ℂ] (freeEnergy hCE).domain where
  toFun ψ := ⟨fullWeyl z (ψ : Carrier), (fullWeyl_mem_freeEnergy_iff hCE z _).mpr ψ.property⟩
  map_add' ψ χ := Subtype.ext ((fullWeyl z).map_add _ _)
  map_smul' c ψ := Subtype.ext ((fullWeyl z).map_smul c _)

def loadShift (g z : Sector 1) : ℝ := 2 * (inner ℂ g z).re

theorem normalized_loadShift (g z : Sector 1) (hg : g ≠ 0) :
    ‖g‖ * coordinateShift (normalized g) z = loadShift g z := by
  have hr := congrArg (fun v : Sector 1 => (inner ℂ v z).re) (recover_normalized g hg)
  simp only [inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  unfold coordinateShift loadShift
  nlinarith [hr]

theorem raw_spectral_integral (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0)
    (ell : ℝ) (ψ : (freeEnergy hCE).domain) :
    inner ℂ (ψ : Carrier) (rawOnFree hCE h hg ell ψ) =
      ∫ x, (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ)
        ∂spectralMeasure (normalized (sqrtOnePhoton hCE h)) (normalized_norm _ hg)
          (ψ : Carrier) := by
  rw [raw_pairing, spectralMeasure,
    integral_withDensity_eq_integral_toReal_smul₀
      ((spectral_density_integrable _ _ _).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (sq_nonneg _)]
    simp only [sourceEmbedding, inner_self_eq_norm_sq_to_K,
      Complex.real_smul, Complex.ofReal_pow, RCLike.ofReal_eq_complex_ofReal]
    ring

theorem raw_weyl_quadratic (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0)
    (ell : ℝ) (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    inner ℂ (fullWeyl z (ψ : Carrier))
        (rawOnFree hCE h hg ell (domainWeyl hCE z ψ)) =
      inner ℂ (ψ : Carrier)
        (rawOnFree hCE h hg (ell + loadShift (sqrtOnePhoton hCE h) z) ψ) := by
  change inner ℂ ((domainWeyl hCE z ψ : (freeEnergy hCE).domain) : Carrier) _ = _
  rw [raw_spectral_integral, raw_spectral_integral]
  change (∫ x, (rawF (ell + ‖sqrtOnePhoton hCE h‖ * x) : ℂ)
    ∂spectralMeasure (normalized (sqrtOnePhoton hCE h)) (normalized_norm _ hg)
      (fullWeyl z (ψ : Carrier))) = _
  rw [spectral_integral_weyl _ _ _ _ _ (by
    exact Complex.continuous_ofReal.comp (NativeRawContactMultiplier.rawF_lipschitz.continuous.comp (by fun_prop)))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    congr 2
    rw [mul_add, normalized_loadShift _ _ hg]
    ring

private theorem domain_linear_zero
    (A : (freeEnergy hCE).domain →ₗ[ℂ] Carrier)
    (hz : ∀ ψ : (freeEnergy hCE).domain, inner ℂ (ψ : Carrier) (A ψ) = 0) : A = 0 := by
  have hp (ψ χ : (freeEnergy hCE).domain) : inner ℂ (ψ : Carrier) (A χ) = 0 := by
    have hid : (4 : ℂ) * inner ℂ (ψ : Carrier) (A χ) =
        inner ℂ ((ψ + χ : (freeEnergy hCE).domain) : Carrier) (A (ψ + χ)) -
        inner ℂ ((ψ - χ : (freeEnergy hCE).domain) : Carrier) (A (ψ - χ)) -
        Complex.I * inner ℂ ((ψ + Complex.I • χ : (freeEnergy hCE).domain) : Carrier)
          (A (ψ + Complex.I • χ)) +
        Complex.I * inner ℂ ((ψ - Complex.I • χ : (freeEnergy hCE).domain) : Carrier)
          (A (ψ - Complex.I • χ)) := by
      simp only [map_add, map_sub, map_smul, Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      ring_nf
      simp only [Complex.I_sq]
      ring
    simp only [hz, sub_self, mul_zero, sub_zero, add_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left (by norm_num)
  apply LinearMap.ext
  intro χ
  change A χ = 0
  have hd : DenseRange (fun ψ : (freeEnergy hCE).domain => (ψ : Carrier)) :=
    (freeEnergy_denseDomain hCE).denseRange_val
  have he : (fun ψ : Carrier => inner ℂ ψ (A χ)) = fun _ => (0 : ℂ) := by
    apply hd.equalizer (by fun_prop) continuous_const
    funext ψ
    exact hp ψ χ
  have hn := congrFun he (A χ)
  exact inner_self_eq_zero.mp hn

def RawWeylCovariance (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0) : Prop :=
  ∀ (ell : ℝ) (z : Sector 1) (ψ : (freeEnergy hCE).domain),
    rawOnFree hCE h hg ell (domainWeyl hCE z ψ) =
      fullWeyl z (rawOnFree hCE h hg (ell + loadShift (sqrtOnePhoton hCE h) z) ψ)

theorem rawWeylCovariance (h : Sector 1) (hg : sqrtOnePhoton hCE h ≠ 0) :
    RawWeylCovariance hCE h hg := by
  intro ell z ψ
  let A : (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
    (fullWeyl z).symm.toLinearEquiv.toLinearMap.comp
      ((rawOnFree hCE h hg ell).comp (domainWeyl hCE z)) -
      rawOnFree hCE h hg (ell + loadShift (sqrtOnePhoton hCE h) z)
  have hA : A = 0 := domain_linear_zero hCE A (fun χ => by
    change inner ℂ (χ : Carrier)
      ((fullWeyl z).symm (rawOnFree hCE h hg ell (domainWeyl hCE z χ)) -
        rawOnFree hCE h hg (ell + loadShift (sqrtOnePhoton hCE h) z) χ) = 0
    rw [inner_sub_right, sub_eq_zero]
    rw [← (fullWeyl z).inner_map_map (χ : Carrier), LinearIsometryEquiv.apply_symm_apply]
    exact raw_weyl_quadratic hCE h hg ell z χ)
  have he := LinearMap.congr_fun hA ψ
  change (fullWeyl z).symm (rawOnFree hCE h hg ell (domainWeyl hCE z ψ)) -
    rawOnFree hCE h hg (ell + loadShift (sqrtOnePhoton hCE h) z) ψ = 0 at he
  have he' := congrArg (fullWeyl z) (sub_eq_zero.mp he)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using he'

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawWeylCovariance
