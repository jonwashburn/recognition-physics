import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentGround
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentResidual

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentKernel

open NativePhotonPhysicalField NativePhotonFockOperators
open NativePhotonSourceHamiltonian NativePhotonExponentialVector
open NativePhotonCanonicalRelation NativePhotonCoherentGround NativePhotonCoherentResidual
noncomputable section

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem hamiltonian_kernel_iff {CE : ℝ} (hCE : 0 < CE)
    (z : Sector 1) (q : ℝ) (ψ : (hamiltonian hCE.le z q).domain) :
    hamiltonian hCE.le z q ψ = 0 ↔
      ∃ c : ℂ, (ψ : Carrier) = c • exponentialVector (-(q : ℂ) • z) := by
  constructor
  · intro hψ
    apply eq_smul_exponentialVector_of_recurrence (-(q : ℂ) • z) (ψ : Carrier)
    intro n
    simpa only [createSector_smul_source, ContinuousLinearMap.smul_apply,
      smul_smul, one_div, div_eq_mul_inv, one_mul, mul_comm] using
      sector_recurrence_of_hamiltonian_eq_zero hCE z q ψ hψ n
  · rintro ⟨c, hc⟩
    let e : (hamiltonian hCE.le z q).domain :=
      ⟨exponentialVector (-(q : ℂ) • z),
        exponentialVector_mem_freeEnergy hCE.le (-(q : ℂ) • z)⟩
    have he : ψ = c • e := Subtype.ext hc
    have hz : hamiltonian hCE.le z q e = 0 :=
      hamiltonian_exponential_zero hCE.le z q
    rw [he]
    change (hamiltonian hCE.le z q).toFun (c • e) = 0
    rw [map_smul]
    change c • hamiltonian hCE.le z q e = 0
    rw [hz, smul_zero]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentKernel
