import RecognitionPhysics.Derivation.Foundation.NativePhotonRawOnFree

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawHamiltonian

open LinearPMap NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonRawOnFree NativePhotonFreeResolvent NativePhotonSourceResolvent
open NativePhotonSourceHamiltonian NativePhotonNeumannPerturbation
open RecognitionPhysics.Cost.RawContactTail

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℂ (Carrier →L[ℂ] Carrier) := inferInstance

variable {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
  (hg : sqrtOnePhoton hCE h ≠ 0) (ell : ℝ)

def rawResolventLinear (r : ℝ) (hr : 0 < r) : Carrier →ₗ[ℂ] Carrier :=
  (rawOnFree hCE h hg ell).comp (freeResolventOnDomain hCE r hr)

theorem rawResolventLinear_norm_le (r : ℝ) (hr : 0 < r)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) (ψ : Carrier) :
    ‖rawResolventLinear hCE h hg ell r hr ψ‖ ≤
      (2 * epsilon + (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / epsilon + rawF ell) * r⁻¹) *
        ‖ψ‖ := by
  let C : ℝ := ‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / epsilon + rawF ell
  have hC : 0 ≤ C := add_nonneg
    (add_nonneg (norm_nonneg _) (div_nonneg (sq_nonneg _) hepsilon.le)) (rawF_nonneg _)
  have hb := rawOnFree_relative_bound hCE h hg ell
    (freeResolventOnDomain hCE r hr ψ) epsilon hepsilon
  change ‖rawResolventLinear hCE h hg ell r hr ψ‖ ≤
    epsilon * ‖freeEnergy hCE ⟨freeResolvent hCE r hr ψ,
      freeResolvent_mem_domain hCE r hr ψ⟩‖ + C * ‖freeResolvent hCE r hr ψ‖ at hb
  calc
    _ ≤ epsilon * ‖freeEnergy hCE ⟨freeResolvent hCE r hr ψ,
          freeResolvent_mem_domain hCE r hr ψ⟩‖ + C * ‖freeResolvent hCE r hr ψ‖ := hb
    _ ≤ epsilon * (2 * ‖ψ‖) + C * (r⁻¹ * ‖ψ‖) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (freeEnergy_freeResolvent_norm_le hCE r hr ψ) hepsilon.le)
        (mul_le_mul_of_nonneg_left (freeResolvent_norm_le hCE r hr ψ) hC)
    _ = _ := by dsimp [C]; ring

def rawResolvent (r : ℝ) (hr : 0 < r) : Carrier →L[ℂ] Carrier :=
  (rawResolventLinear hCE h hg ell r hr).mkContinuous
    (2 * 1 + (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / 1 + rawF ell) * r⁻¹)
    (rawResolventLinear_norm_le hCE h hg ell r hr 1 zero_lt_one)

theorem rawResolvent_apply (r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    rawResolvent hCE h hg ell r hr ψ = rawOnFree hCE h hg ell
      ⟨freeResolvent hCE r hr ψ, freeResolvent_mem_domain hCE r hr ψ⟩ := rfl

theorem rawResolvent_norm_le (r : ℝ) (hr : 0 < r)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ‖rawResolvent hCE h hg ell r hr‖ ≤
      2 * epsilon + (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / epsilon + rawF ell) * r⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact add_nonneg (mul_nonneg (by norm_num) hepsilon.le)
      (mul_nonneg (add_nonneg (add_nonneg (norm_nonneg _)
        (div_nonneg (sq_nonneg _) hepsilon.le)) (rawF_nonneg _)) (inv_nonneg.mpr hr.le))
  · exact rawResolventLinear_norm_le hCE h hg ell r hr epsilon hepsilon

def hamiltonian : Carrier →ₗ.[ℂ] Carrier :=
  perturbed (freeEnergy hCE) (rawOnFree hCE h hg ell)

theorem hamiltonian_domain :
    (hamiltonian hCE h hg ell).domain = (freeEnergy hCE).domain := rfl

theorem hamiltonian_apply (ψ : (freeEnergy hCE).domain) :
    hamiltonian hCE h hg ell ψ = freeEnergy hCE ψ + rawOnFree hCE h hg ell ψ := rfl

theorem hamiltonian_isSelfAdjoint : IsSelfAdjoint (hamiltonian hCE h hg ell) := by
  obtain ⟨epsilon, hepsilon, r, hr, hsmall⟩ := smallness_parameters
    1 0 (‖sqrtOnePhoton hCE h‖ + rawF ell) (‖h‖ ^ 2)
    (by norm_num) (by norm_num)
    (add_nonneg (norm_nonneg _) (rawF_nonneg _)) (sq_nonneg _)
  have hT : ‖rawResolvent hCE h hg ell r hr‖ < 1 :=
    (rawResolvent_norm_le hCE h hg ell r hr epsilon hepsilon).trans_lt
      (by convert hsmall using 1; ring)
  exact perturbed_isSelfAdjoint (freeEnergy hCE) (rawOnFree hCE h hg ell)
    (freeEnergy_denseDomain hCE) (freeEnergy_isFormalAdjoint hCE)
    (rawOnFree_symmetric hCE h hg ell) (freeResolvent hCE r hr)
    (freeResolvent_mem_domain hCE r hr) r
    (fun ψ => by rw [freeEnergy_freeResolvent, sub_add_cancel])
    (rawResolvent hCE h hg ell r hr) (rawResolvent_apply hCE h hg ell r hr) hT

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawHamiltonian
