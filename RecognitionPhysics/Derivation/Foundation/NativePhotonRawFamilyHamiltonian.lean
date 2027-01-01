import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamily

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyHamiltonian

open LinearPMap NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonRawFamily NativePhotonFreeResolvent NativePhotonSourceResolvent
open NativePhotonSourceHamiltonian NativePhotonNeumannPerturbation
open NativePhotonCoupledOperator

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℂ (Carrier →L[ℂ] Carrier) := inferInstance

variable {ι : Type*} [Fintype ι] {CE : ℝ} (hCE : 0 ≤ CE)
  (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ)

def interactionResolventLinear (r : ℝ) (hr : 0 < r) : Carrier →ₗ[ℂ] Carrier :=
  (interaction hCE c h ell).comp (freeResolventOnDomain hCE r hr)

theorem interactionResolventLinear_norm_le (r : ℝ) (hr : 0 < r)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (ψ : Carrier) :
    ‖interactionResolventLinear hCE c h ell r hr ψ‖ ≤
      (2 * totalWeight c * epsilon +
        (fieldLoad hCE c h ell + energyLoad c h / epsilon) * r⁻¹) * ‖ψ‖ := by
  let C := fieldLoad hCE c h ell + energyLoad c h / epsilon
  have hC : 0 ≤ C := add_nonneg (fieldLoad_nonneg hCE c h ell)
    (div_nonneg (energyLoad_nonneg c h) hepsilon.le)
  have hb := interaction_relative_bound hCE c h ell
    (freeResolventOnDomain hCE r hr ψ) epsilon hepsilon
  change ‖interactionResolventLinear hCE c h ell r hr ψ‖ ≤
    totalWeight c * epsilon * ‖freeEnergy hCE ⟨freeResolvent hCE r hr ψ,
      freeResolvent_mem_domain hCE r hr ψ⟩‖ + C * ‖freeResolvent hCE r hr ψ‖ at hb
  calc
    _ ≤ totalWeight c * epsilon * ‖freeEnergy hCE ⟨freeResolvent hCE r hr ψ,
        freeResolvent_mem_domain hCE r hr ψ⟩‖ + C * ‖freeResolvent hCE r hr ψ‖ := hb
    _ ≤ totalWeight c * epsilon * (2 * ‖ψ‖) + C * (r⁻¹ * ‖ψ‖) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (freeEnergy_freeResolvent_norm_le hCE r hr ψ)
        (mul_nonneg (totalWeight_nonneg c) hepsilon.le))
        (mul_le_mul_of_nonneg_left (freeResolvent_norm_le hCE r hr ψ) hC)
    _ = _ := by dsimp [C]; ring

def interactionResolvent (r : ℝ) (hr : 0 < r) : Carrier →L[ℂ] Carrier :=
  (interactionResolventLinear hCE c h ell r hr).mkContinuous
    (2 * totalWeight c * 1 + (fieldLoad hCE c h ell + energyLoad c h / 1) * r⁻¹)
    (interactionResolventLinear_norm_le hCE c h ell r hr 1 zero_lt_one)

theorem interactionResolvent_apply (r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    interactionResolvent hCE c h ell r hr ψ = interaction hCE c h ell
      ⟨freeResolvent hCE r hr ψ, freeResolvent_mem_domain hCE r hr ψ⟩ := rfl

theorem interactionResolvent_norm_le (r : ℝ) (hr : 0 < r)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ‖interactionResolvent hCE c h ell r hr‖ ≤ 2 * totalWeight c * epsilon +
      (fieldLoad hCE c h ell + energyLoad c h / epsilon) * r⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (totalWeight_nonneg c))
      hepsilon.le) (mul_nonneg (add_nonneg (fieldLoad_nonneg hCE c h ell)
        (div_nonneg (energyLoad_nonneg c h) hepsilon.le)) (inv_nonneg.mpr hr.le))
  · exact interactionResolventLinear_norm_le hCE c h ell r hr epsilon hepsilon

def hamiltonian : Carrier →ₗ.[ℂ] Carrier :=
  perturbed (freeEnergy hCE) (interaction hCE c h ell)

theorem hamiltonian_domain :
    (hamiltonian hCE c h ell).domain = (freeEnergy hCE).domain := rfl

theorem hamiltonian_apply (ψ : (freeEnergy hCE).domain) :
    hamiltonian hCE c h ell ψ = freeEnergy hCE ψ + interaction hCE c h ell ψ := rfl

theorem hamiltonian_isSelfAdjoint : IsSelfAdjoint (hamiltonian hCE c h ell) := by
  obtain ⟨epsilon, hepsilon, r, hr, hsmall⟩ := smallness_parameters
    (totalWeight c + 1) 0 (fieldLoad hCE c h ell) (energyLoad c h)
    (by linarith [totalWeight_nonneg c]) (by norm_num)
    (fieldLoad_nonneg hCE c h ell) (energyLoad_nonneg c h)
  have hC : 0 ≤ (fieldLoad hCE c h ell + energyLoad c h / epsilon) * r⁻¹ :=
    mul_nonneg (add_nonneg (fieldLoad_nonneg hCE c h ell)
      (div_nonneg (energyLoad_nonneg c h) hepsilon.le)) (inv_nonneg.mpr hr.le)
  have hT : ‖interactionResolvent hCE c h ell r hr‖ < 1 := by
    apply (interactionResolvent_norm_le hCE c h ell r hr epsilon hepsilon).trans_lt
    have := mul_nonneg (totalWeight_nonneg c) hC
    nlinarith
  exact perturbed_isSelfAdjoint (freeEnergy hCE) (interaction hCE c h ell)
    (freeEnergy_denseDomain hCE) (freeEnergy_isFormalAdjoint hCE)
    (interaction_symmetric hCE c h ell) (freeResolvent hCE r hr)
    (freeResolvent_mem_domain hCE r hr) r
    (fun ψ => by rw [freeEnergy_freeResolvent, sub_add_cancel])
    (interactionResolvent hCE c h ell r hr)
    (interactionResolvent_apply hCE c h ell r hr) hT

def plusBounded (V : Carrier →L[ℂ] Carrier) : Carrier →ₗ.[ℂ] Carrier :=
  boundedPerturb (hamiltonian hCE c h ell) V

theorem plusBounded_domain (V : Carrier →L[ℂ] Carrier) :
    (plusBounded hCE c h ell V).domain = (freeEnergy hCE).domain := rfl

theorem plusBounded_apply (V : Carrier →L[ℂ] Carrier) (ψ : (freeEnergy hCE).domain) :
    plusBounded hCE c h ell V ψ =
      freeEnergy hCE ψ + interaction hCE c h ell ψ + V (ψ : Carrier) := rfl

theorem plusBounded_isSelfAdjoint (V : Carrier →L[ℂ] Carrier)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y)) :
    IsSelfAdjoint (plusBounded hCE c h ell V) :=
  boundedPerturb_isSelfAdjoint _ (hamiltonian_isSelfAdjoint hCE c h ell) V hV

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyHamiltonian
