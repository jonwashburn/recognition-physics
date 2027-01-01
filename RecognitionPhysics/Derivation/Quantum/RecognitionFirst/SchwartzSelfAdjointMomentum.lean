import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzSelfAdjointPosition
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Momentum on a test domain

Read the domain and closure hypotheses with each assertion of
self-adjointness. The domain forms part of an unbounded operator.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators

open MeasureTheory FourierTransform

def hilbertFourier : Hilbert ≃ₗᵢ[ℂ] Hilbert := Lp.fourierTransformₗᵢ ℝ ℂ

def schwartzFourier : Domain ≃L[ℂ] Domain := SchwartzMap.fourierTransformCLE ℂ

@[simp] theorem fourier_inclusion (f : Domain) :
    hilbertFourier (inclusion f) = inclusion (schwartzFourier f) :=
  SchwartzMap.toLp_fourierTransform_eq f

theorem fourier_momentum (action : ℝ) (f : Domain) :
    schwartzFourier (momentum action f) =
      ((2 * Real.pi * action : ℝ) : ℂ) • position (schwartzFourier f) := by
  change schwartzFourier ((-Complex.I * (action : ℂ)) • SchwartzMap.derivCLM ℂ f) = _
  rw [map_smul]
  ext x
  have h := congrFun (Real.fourier_deriv f.integrable f.differentiable
    (SchwartzMap.derivCLM ℂ f).integrable) x
  change (𝓕 (SchwartzMap.derivCLM ℂ f) : Domain) x =
    (2 * Real.pi * Complex.I * (x : ℂ)) • (schwartzFourier f) x at h
  change (-Complex.I * (action : ℂ)) • (𝓕 (SchwartzMap.derivCLM ℂ f) : Domain) x = _
  rw [h]
  simp only [SchwartzMap.smul_apply, position_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring_nf
  simp [Complex.I_sq]

def momentumRestriction (action : ℝ) : Hilbert →ₗ.[ℂ] Hilbert :=
  restriction (momentum action).toLinearMap

theorem momentumRestriction_symmetric (action : ℝ) :
    (momentumRestriction action).IsFormalAdjoint (momentumRestriction action) := by
  intro x y
  obtain ⟨f, rfl⟩ := domainEquiv.surjective x
  obtain ⟨g, rfl⟩ := domainEquiv.surjective y
  simpa only [momentumRestriction, restriction_apply, domainEquiv_coe,
    ContinuousLinearMap.coe_coe] using momentum_symmetric action f g

def maximalMomentum (action : ℝ) : Hilbert →ₗ.[ℂ] Hilbert :=
  (momentumRestriction action).adjoint

theorem action_fourier_scale_ne_zero (action : ℝ) (ha : action ≠ 0) :
    ((2 * Real.pi * action : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    Real.pi_ne_zero) ha

theorem momentum_adjoint_fourier_pairing (action : ℝ) (ha : action ≠ 0)
    (y : (maximalMomentum action).domain) (f : Domain) :
    inner ℂ ((((2 * Real.pi * action : ℝ) : ℂ)⁻¹) •
      hilbertFourier (maximalMomentum action y)) (inclusion f) =
    inner ℂ (hilbertFourier (y : Hilbert)) (inclusion (position f)) := by
  let ψ := schwartzFourier.symm f
  have h := LinearPMap.adjoint_isFormalAdjoint
    (restriction_dense (momentum action).toLinearMap) y (domainEquiv ψ)
  simp only [restriction_apply, domainEquiv_coe, ContinuousLinearMap.coe_coe] at h
  change inner ℂ (maximalMomentum action y) (inclusion ψ) =
    inner ℂ (y : Hilbert) (inclusion (momentum action ψ)) at h
  rw [← hilbertFourier.inner_map_map (maximalMomentum action y) (inclusion ψ),
    ← hilbertFourier.inner_map_map (y : Hilbert) (inclusion (momentum action ψ)),
    fourier_inclusion, fourier_inclusion, fourier_momentum, map_smul,
    show schwartzFourier ψ = f from schwartzFourier.apply_symm_apply f,
    inner_smul_right] at h
  rw [inner_smul_left, map_inv₀, Complex.conj_ofReal, h]
  rw [← mul_assoc, inv_mul_cancel₀ (action_fourier_scale_ne_zero action ha), one_mul]

theorem fourier_mem_position_domain (action : ℝ) (ha : action ≠ 0)
    (y : (maximalMomentum action).domain) :
    hilbertFourier (y : Hilbert) ∈ maximalPosition.domain := by
  apply LinearPMap.mem_adjoint_domain_of_exists
  refine ⟨(((2 * Real.pi * action : ℝ) : ℂ)⁻¹) •
    hilbertFourier (maximalMomentum action y), ?_⟩
  intro v
  obtain ⟨f, rfl⟩ := domainEquiv.surjective v
  simpa only [positionRestriction, restriction_apply, domainEquiv_coe,
    ContinuousLinearMap.coe_coe] using momentum_adjoint_fourier_pairing action ha y f

def momentumFourierDomain (action : ℝ) (ha : action ≠ 0)
    (y : (maximalMomentum action).domain) : maximalPosition.domain :=
  ⟨hilbertFourier (y : Hilbert), fourier_mem_position_domain action ha y⟩

theorem maximalPosition_fourier_momentum (action : ℝ) (ha : action ≠ 0)
    (y : (maximalMomentum action).domain) :
    maximalPosition (momentumFourierDomain action ha y) =
      (((2 * Real.pi * action : ℝ) : ℂ)⁻¹) •
        hilbertFourier (maximalMomentum action y) := by
  apply LinearPMap.adjoint_apply_eq (restriction_dense position.toLinearMap)
  intro v
  obtain ⟨f, rfl⟩ := domainEquiv.surjective v
  simpa only [restriction_apply, domainEquiv_coe, ContinuousLinearMap.coe_coe,
    momentumFourierDomain] using momentum_adjoint_fourier_pairing action ha y f

theorem fourier_maximalMomentum (action : ℝ) (ha : action ≠ 0)
    (y : (maximalMomentum action).domain) :
    hilbertFourier (maximalMomentum action y) =
      ((2 * Real.pi * action : ℝ) : ℂ) •
        maximalPosition (momentumFourierDomain action ha y) := by
  rw [maximalPosition_fourier_momentum, smul_smul,
    mul_inv_cancel₀ (action_fourier_scale_ne_zero action ha), one_smul]

theorem maximalMomentum_symmetric (action : ℝ) (ha : action ≠ 0) :
    (maximalMomentum action).IsFormalAdjoint (maximalMomentum action) := by
  intro f g
  rw [← hilbertFourier.inner_map_map (maximalMomentum action f) (g : Hilbert),
    ← hilbertFourier.inner_map_map (f : Hilbert) (maximalMomentum action g),
    fourier_maximalMomentum action ha f, fourier_maximalMomentum action ha g,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  congr 1
  exact maximalPosition_symmetric (momentumFourierDomain action ha f)
    (momentumFourierDomain action ha g)

theorem maximalMomentum_selfAdjoint (action : ℝ) (ha : action ≠ 0) :
    IsSelfAdjoint (maximalMomentum action) :=
  adjoint_selfAdjoint_of_symmetric (momentumRestriction action)
    (restriction_dense (momentum action).toLinearMap) (momentumRestriction_symmetric action)
    (maximalMomentum_symmetric action ha)

theorem momentumRestriction_le_maximal (action : ℝ) :
    momentumRestriction action ≤ maximalMomentum action :=
  LinearPMap.IsFormalAdjoint.le_adjoint (restriction_dense (momentum action).toLinearMap)
    (momentumRestriction_symmetric action)

theorem mem_maximalMomentum_domain_iff (action : ℝ) (ha : action ≠ 0) (f : Hilbert) :
    f ∈ (maximalMomentum action).domain ↔
      hilbertFourier f ∈ maximalPosition.domain := by
  constructor
  · intro hf
    exact fourier_mem_position_domain action ha ⟨f, hf⟩
  · intro hf
    apply LinearPMap.mem_adjoint_domain_of_exists
    let z : maximalPosition.domain := ⟨hilbertFourier f, hf⟩
    refine ⟨hilbertFourier.symm (((2 * Real.pi * action : ℝ) : ℂ) •
      maximalPosition z), ?_⟩
    intro v
    obtain ⟨g, rfl⟩ := domainEquiv.surjective v
    change inner ℂ _ (inclusion g) = inner ℂ f (momentumRestriction action (domainEquiv g))
    rw [show momentumRestriction action (domainEquiv g) = inclusion (momentum action g) from
      restriction_apply (momentum action).toLinearMap g]
    rw [← hilbertFourier.inner_map_map _ (inclusion g),
      ← hilbertFourier.inner_map_map f (inclusion (momentum action g)),
      hilbertFourier.apply_symm_apply, fourier_inclusion, fourier_inclusion,
      fourier_momentum, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    congr 1
    have h := LinearPMap.adjoint_isFormalAdjoint
      (restriction_dense position.toLinearMap) z (domainEquiv (schwartzFourier g))
    simpa only [restriction_apply, domainEquiv_coe, ContinuousLinearMap.coe_coe] using h

theorem mem_maximalMomentum_domain_iff_memLp (action : ℝ) (ha : action ≠ 0) (f : Hilbert) :
    f ∈ (maximalMomentum action).domain ↔
      MemLp (fun x : ℝ => (x : ℂ) * (hilbertFourier f) x) 2 volume := by
  rw [mem_maximalMomentum_domain_iff action ha, mem_maximalPosition_domain_iff]

def positionDomain (f : Domain) : maximalPosition.domain :=
  ⟨inclusion f, positionRestriction_le_maximal.1 (domainEquiv f).property⟩

def momentumDomain (action : ℝ) (f : Domain) : (maximalMomentum action).domain :=
  ⟨inclusion f, (momentumRestriction_le_maximal action).1 (domainEquiv f).property⟩

@[simp] theorem maximalPosition_on_schwartz (f : Domain) :
    maximalPosition (positionDomain f) = inclusion (position f) := by
  calc
    maximalPosition (positionDomain f) = positionRestriction (domainEquiv f) :=
      (positionRestriction_le_maximal.2 rfl).symm
    _ = inclusion (position f) := restriction_apply position.toLinearMap f

@[simp] theorem maximalMomentum_on_schwartz (action : ℝ) (f : Domain) :
    maximalMomentum action (momentumDomain action f) = inclusion (momentum action f) := by
  calc
    maximalMomentum action (momentumDomain action f) =
        momentumRestriction action (domainEquiv f) :=
      ((momentumRestriction_le_maximal action).2 rfl).symm
    _ = inclusion (momentum action f) := restriction_apply (momentum action).toLinearMap f

theorem maximal_canonical_commutator (action : ℝ) (f : Domain) :
    maximalPosition (positionDomain (momentum action f)) -
      maximalMomentum action (momentumDomain action (position f)) =
        (Complex.I * (action : ℂ)) • inclusion f := by
  rw [maximalPosition_on_schwartz, maximalMomentum_on_schwartz]
  exact canonical_commutator_L2 action f

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators
