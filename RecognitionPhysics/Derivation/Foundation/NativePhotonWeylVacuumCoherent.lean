import RecognitionPhysics.Derivation.Foundation.NativePhotonRawVacuumExpectation
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentExpectation
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeWholeSourceIncomingPhotonMinimum

open NativePhotonPhysicalField NativePhotonPhysicalVacuum
open NativePhotonCoherentExpectation NativePhotonExponentialVector
open NativePhotonRawVacuumExpectation
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

theorem weyl_vacuum_eq_coherent (z : Sector 1) :
    fullWeyl z vacuum = coherentVector z := by
  let r : ℝ := Real.exp (-‖z‖ ^ 2 / 2)
  have hi : inner ℂ z z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hc : -((‖z‖ ^ 2 : ℝ) : ℂ) / 2 = ((-‖z‖ ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hw : fullWeyl z vacuum = (r : ℂ) • exponentialVector z := by
    rw [← exponentialVector_zero_eq_vacuum, fullWeyl_generator, zero_add,
      amplitude, inner_zero_right, sub_zero, hi, hc, ← Complex.ofReal_exp]
  have hn := (fullWeyl z).norm_map vacuum
  rw [hw, norm_smul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    vacuum_norm] at hn
  have hne : ‖exponentialVector z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (exponentialVector_ne_zero z)
  have hr : r = ‖exponentialVector z‖⁻¹ := by
    rw [← one_div]
    exact (eq_div_iff hne).mpr hn
  rw [hw, coherentVector, coherentScale, hr]

end RecognitionPhysics.Derivation.Foundation.NativeWholeSourceIncomingPhotonMinimum
end
