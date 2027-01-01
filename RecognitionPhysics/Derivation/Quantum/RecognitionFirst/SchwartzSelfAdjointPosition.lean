import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators

open MeasureTheory

def domainEquiv : Domain ≃ₗ[ℂ] LinearMap.range inclusion.toLinearMap :=
  LinearEquiv.ofInjective inclusion.toLinearMap inclusion_injective

@[simp] theorem domainEquiv_coe (f : Domain) :
    (domainEquiv f : Hilbert) = inclusion f := rfl

def restriction (T : Domain →ₗ[ℂ] Domain) : Hilbert →ₗ.[ℂ] Hilbert where
  domain := LinearMap.range inclusion.toLinearMap
  toFun := inclusion.toLinearMap.comp (T.comp domainEquiv.symm.toLinearMap)

@[simp] theorem restriction_apply (T : Domain →ₗ[ℂ] Domain) (f : Domain) :
    restriction T (domainEquiv f) = inclusion (T f) := by
  change inclusion (T (domainEquiv.symm (domainEquiv f))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem restriction_dense (T : Domain →ₗ[ℂ] Domain) :
    Dense ((restriction T).domain : Set Hilbert) := inclusion_dense

def positionRestriction : Hilbert →ₗ.[ℂ] Hilbert := restriction position.toLinearMap

theorem positionRestriction_symmetric :
    positionRestriction.IsFormalAdjoint positionRestriction := by
  intro x y
  obtain ⟨f, rfl⟩ := domainEquiv.surjective x
  obtain ⟨g, rfl⟩ := domainEquiv.surjective y
  simpa only [positionRestriction, restriction_apply, domainEquiv_coe,
    ContinuousLinearMap.coe_coe] using position_symmetric f g

theorem adjoint_selfAdjoint_of_symmetric
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hD : Dense (A.domain : Set H))
    (hA : A.IsFormalAdjoint A)
    (hAdj : A.adjoint.IsFormalAdjoint A.adjoint) :
    IsSelfAdjoint A.adjoint := by
  have hLe : A ≤ A.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hD hA
  have hDA : Dense (A.adjoint.domain : Set H) := Dense.mono hLe.1 hD
  rw [LinearPMap.isSelfAdjoint_def]
  apply le_antisymm
  · apply LinearPMap.IsFormalAdjoint.le_adjoint hD
    intro x y
    let x' : A.adjoint.domain := ⟨(x : H), hLe.1 x.property⟩
    calc
      inner ℂ (A x) (y : H) = inner ℂ (A.adjoint x') (y : H) := by
        rw [hLe.2 (x := x) (y := x') rfl]
      _ = inner ℂ (x : H) (A.adjoint.adjoint y) :=
        (LinearPMap.adjoint_isFormalAdjoint hDA).symm x' y
  · exact LinearPMap.IsFormalAdjoint.le_adjoint hDA hAdj

theorem inner_inclusion_left (f : Domain) (g : Hilbert) :
    inner ℂ (inclusion f) g = ∫ x : ℝ, star (f x) * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  change inner ℂ ((f.toLp 2 volume) x) (g x) = _
  rw [hx]
  simp only [RCLike.inner_apply', Complex.star_def]

theorem locallyIntegrable_position (f : Hilbert) :
    LocallyIntegrable (fun x : ℝ => (x : ℂ) * f x) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  exact IntegrableOn.continuousOn_mul (by fun_prop)
    (((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK) hK

theorem adjoint_position_ae (y : positionRestriction.adjoint.domain) :
    (positionRestriction.adjoint y : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ => (x : ℂ) * (y : Hilbert) x := by
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp _).locallyIntegrable (by norm_num)) (locallyIntegrable_position y)
  intro g hg hc
  let φ : Domain := (hc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hg)
  have h := (LinearPMap.adjoint_isFormalAdjoint
    (restriction_dense position.toLinearMap)).symm (domainEquiv φ) y
  change inner ℂ (positionRestriction (domainEquiv φ)) (y : Hilbert) =
    inner ℂ (inclusion φ) (positionRestriction.adjoint y) at h
  rw [show positionRestriction (domainEquiv φ) = inclusion (position φ) from
    restriction_apply position.toLinearMap φ, inner_inclusion_left,
    inner_inclusion_left] at h
  have hφ (x : ℝ) : φ x = (g x : ℂ) := rfl
  simp only [position_apply, hφ, star_mul, Complex.star_def, Complex.conj_ofReal] at h
  change (∫ x : ℝ, (g x : ℂ) * (positionRestriction.adjoint y) x) =
    ∫ x : ℝ, (g x : ℂ) * ((x : ℂ) * (y : Hilbert) x)
  rw [← h]
  congr 1
  funext x
  ring

def maximalPosition : Hilbert →ₗ.[ℂ] Hilbert := positionRestriction.adjoint

theorem maximalPosition_symmetric : maximalPosition.IsFormalAdjoint maximalPosition := by
  intro f g
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [adjoint_position_ae f, adjoint_position_ae g] with x hf hg
  change inner ℂ ((positionRestriction.adjoint f) x) ((g : Hilbert) x) =
    inner ℂ ((f : Hilbert) x) ((positionRestriction.adjoint g) x)
  rw [hf, hg]
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  ring

theorem maximalPosition_selfAdjoint : IsSelfAdjoint maximalPosition :=
  adjoint_selfAdjoint_of_symmetric positionRestriction
    (restriction_dense position.toLinearMap) positionRestriction_symmetric
    maximalPosition_symmetric

theorem positionRestriction_le_maximal : positionRestriction ≤ maximalPosition :=
  LinearPMap.IsFormalAdjoint.le_adjoint (restriction_dense position.toLinearMap)
    positionRestriction_symmetric

theorem mem_maximalPosition_domain_iff (f : Hilbert) :
    f ∈ maximalPosition.domain ↔
      MemLp (fun x : ℝ => (x : ℂ) * f x) 2 volume := by
  constructor
  · intro hf
    exact MemLp.ae_eq (adjoint_position_ae ⟨f, hf⟩) (Lp.memLp _)
  · intro hf
    apply LinearPMap.mem_adjoint_domain_of_exists
    refine ⟨hf.toLp _, ?_⟩
    intro v
    obtain ⟨g, rfl⟩ := domainEquiv.surjective v
    change inner ℂ (hf.toLp _) (inclusion g) =
      inner ℂ f (positionRestriction (domainEquiv g))
    rw [show positionRestriction (domainEquiv g) = inclusion (position g) from
      restriction_apply position.toLinearMap g, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp, g.coeFn_toLp 2 volume,
      (position g).coeFn_toLp 2 volume] with x hx hg hpg
    change inner ℂ ((hf.toLp _) x) ((g.toLp 2 volume) x) =
      inner ℂ (f x) (((position g).toLp 2 volume) x)
    rw [hx, hg, hpg, position_apply]
    simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
    ring

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCanonicalOperators
