import RecognitionPhysics.Derivation.Foundation.NativePhotonRawWeylCovariance
import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamily

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyWeylTransport

open NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonRawFamily NativePhotonRawWeylCovariance
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped BigOperators

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

variable {CE : ℝ} (hCE : 0 ≤ CE)

theorem raw_weyl_transport (h z : Sector 1) (ell : ℝ)
    (ψ : (freeEnergy hCE).domain) :
    raw hCE h ell (domainWeyl hCE z ψ) =
      fullWeyl z (raw hCE h
        (ell + loadShift (sqrtOnePhoton hCE h) z) ψ) := by
  by_cases hg : sqrtOnePhoton hCE h = 0
  · have hs : loadShift (sqrtOnePhoton hCE h) z = 0 := by
      simp [loadShift, hg]
    rw [raw_of_zero hCE h ell hg, hs,
      raw_of_zero hCE h (ell + 0) hg]
    simp only [add_zero, LinearMap.smul_apply, Submodule.subtype_apply,
      LinearIsometryEquiv.map_smul]
    rfl
  · rw [raw_of_ne_zero hCE h ell hg,
      raw_of_ne_zero hCE h (ell + loadShift (sqrtOnePhoton hCE h) z) hg]
    exact rawWeylCovariance hCE h hg ell z ψ

theorem interaction_weyl_transport {ι : Type*} [Fintype ι]
    (c : ι → ℝ) (h : ι → Sector 1) (ell : ι → ℝ)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    interaction hCE c h ell (domainWeyl hCE z ψ) =
      fullWeyl z (interaction hCE c h
        (fun i => ell i + loadShift (sqrtOnePhoton hCE (h i)) z) ψ) := by
  rw [interaction_apply, interaction_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, raw_weyl_transport hCE]

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyWeylTransport
