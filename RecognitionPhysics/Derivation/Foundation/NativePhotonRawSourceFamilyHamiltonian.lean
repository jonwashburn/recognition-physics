import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyHamiltonian

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawSourceFamilyHamiltonian

open LinearPMap NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonRawFamily NativePhotonFreeResolvent NativePhotonSourceResolvent
open NativePhotonFieldRelativeBound NativePhotonSourceHamiltonian
open NativePhotonNeumannPerturbation NativePhotonCoupledOperator
open scoped InnerProductSpace

local instance : NormedSpace ℂ Carrier := inferInstance

variable {ι : Type*} [Fintype ι] {CE : ℝ} (hCE : 0 ≤ CE)
  (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ) (z : Sector 1)

def perturbation : (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
  interaction hCE c h ell + sourceFieldOnFree hCE z

theorem perturbation_apply (ψ : (freeEnergy hCE).domain) :
    perturbation hCE c h ell z ψ =
      interaction hCE c h ell ψ + sourceFieldOnFree hCE z ψ := rfl

theorem perturbation_symmetric (ψ φ : (freeEnergy hCE).domain) :
    inner ℂ (perturbation hCE c h ell z ψ) (φ : Carrier) =
      inner ℂ (ψ : Carrier) (perturbation hCE c h ell z φ) := by
  rw [perturbation_apply, perturbation_apply, inner_add_left, inner_add_right,
    interaction_symmetric, sourceFieldOnFree_symmetric]

def resolventInteraction (r : ℝ) (hr : 0 < r) : Carrier →L[ℂ] Carrier :=
  NativePhotonRawFamilyHamiltonian.interactionResolvent hCE c h ell r hr +
    sourceResolvent hCE z r hr

theorem resolventInteraction_apply (r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    resolventInteraction hCE c h ell z r hr ψ =
      perturbation hCE c h ell z
        ⟨freeResolvent hCE r hr ψ, freeResolvent_mem_domain hCE r hr ψ⟩ := by
  rw [resolventInteraction, ContinuousLinearMap.add_apply,
    NativePhotonRawFamilyHamiltonian.interactionResolvent_apply,
    sourceResolvent_apply, perturbation_apply]

theorem resolventInteraction_norm_le (r : ℝ) (hr : 0 < r)
    (ε : ℝ) (hε : 0 < ε) :
    ‖resolventInteraction hCE c h ell z r hr‖ ≤
      2 * (totalWeight c + 1) * ε +
        ((fieldLoad hCE c h ell + ‖energy hCE 1 z‖) +
          (energyLoad c h + ‖sqrtOnePhoton hCE z‖ ^ 2) / ε) * r⁻¹ := by
  calc
    _ ≤ ‖NativePhotonRawFamilyHamiltonian.interactionResolvent hCE c h ell r hr‖ +
        ‖sourceResolvent hCE z r hr‖ := norm_add_le _ _
    _ ≤ (2 * totalWeight c * ε +
        (fieldLoad hCE c h ell + energyLoad c h / ε) * r⁻¹) +
        (2 * ε + (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε) * r⁻¹) :=
      add_le_add
        (NativePhotonRawFamilyHamiltonian.interactionResolvent_norm_le hCE c h ell r hr ε hε)
        (sourceResolvent_norm_le hCE z r hr ε hε)
    _ = _ := by ring

def hamiltonian : Carrier →ₗ.[ℂ] Carrier :=
  perturbed (freeEnergy hCE) (perturbation hCE c h ell z)

theorem hamiltonian_domain :
    (hamiltonian hCE c h ell z).domain = (freeEnergy hCE).domain := rfl

theorem hamiltonian_apply (ψ : (freeEnergy hCE).domain) :
    hamiltonian hCE c h ell z ψ = freeEnergy hCE ψ +
      interaction hCE c h ell ψ + sourceFieldOnFree hCE z ψ := by
  change freeEnergy hCE ψ + (interaction hCE c h ell ψ + sourceFieldOnFree hCE z ψ) = _
  exact (add_assoc _ _ _).symm

theorem hamiltonian_isSelfAdjoint : IsSelfAdjoint (hamiltonian hCE c h ell z) := by
  let d := fieldLoad hCE c h ell + ‖energy hCE 1 z‖
  let e := energyLoad c h + ‖sqrtOnePhoton hCE z‖ ^ 2
  have hd : 0 ≤ d := add_nonneg (fieldLoad_nonneg hCE c h ell) (norm_nonneg _)
  have he : 0 ≤ e := add_nonneg (energyLoad_nonneg c h) (sq_nonneg _)
  obtain ⟨ε, hε, r, hr, hsmall⟩ := smallness_parameters
    (totalWeight c + 1) 0 d e
    (by linarith [totalWeight_nonneg c]) (by norm_num) hd he
  have hC : 0 ≤ (d + e / ε) * r⁻¹ :=
    mul_nonneg (add_nonneg hd (div_nonneg he hε.le)) (inv_nonneg.mpr hr.le)
  have hT : ‖resolventInteraction hCE c h ell z r hr‖ < 1 := by
    apply (resolventInteraction_norm_le hCE c h ell z r hr ε hε).trans_lt
    change 2 * (totalWeight c + 1) * ε + (d + e / ε) * r⁻¹ < 1
    have := mul_nonneg (totalWeight_nonneg c) hC
    nlinarith
  exact perturbed_isSelfAdjoint (freeEnergy hCE) (perturbation hCE c h ell z)
    (freeEnergy_denseDomain hCE) (freeEnergy_isFormalAdjoint hCE)
    (perturbation_symmetric hCE c h ell z) (freeResolvent hCE r hr)
    (freeResolvent_mem_domain hCE r hr) r
    (fun ψ => by rw [freeEnergy_freeResolvent, sub_add_cancel])
    (resolventInteraction hCE c h ell z r hr)
    (resolventInteraction_apply hCE c h ell z r hr) hT

def plusBounded (V : Carrier →L[ℂ] Carrier) : Carrier →ₗ.[ℂ] Carrier :=
  boundedPerturb (hamiltonian hCE c h ell z) V

theorem plusBounded_isSelfAdjoint (V : Carrier →L[ℂ] Carrier)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y)) :
    IsSelfAdjoint (plusBounded hCE c h ell z V) :=
  boundedPerturb_isSelfAdjoint _ (hamiltonian_isSelfAdjoint hCE c h ell z) V hV

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawSourceFamilyHamiltonian
