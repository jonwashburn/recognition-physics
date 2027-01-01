import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentGround

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaInteractingResponseBridgeProbe

open RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalField
open RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum
open RecognitionPhysics.Derivation.Foundation.NativePhotonFockOperators
open RecognitionPhysics.Derivation.Foundation.NativePhotonFockEnergyBounds
open RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedInsertion
open RecognitionPhysics.Derivation.Foundation.NativePhotonAnnihilationEnergy
open RecognitionPhysics.Derivation.Foundation.NativePhotonFieldRelativeBound
open RecognitionPhysics.Derivation.Foundation.NativePhotonSourceHamiltonian
open RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentGround
open scoped InnerProductSpace

noncomputable section

def bareVacuumEnergy {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) : ℝ :=
  (inner ℂ vacuum (hamiltonian hCE z q (domainVacuum hCE))).re

private theorem vacuum_source_orthogonal {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    inner ℂ vacuum (sourceFieldValue hCE z vacuum
      (freeEnergy_hasFiniteEnergy hCE (domainVacuum hCE))) = 0 := by
  simp only [sourceFieldValue, creation_vacuum, annihilation_vacuum, add_zero]
  rw [vacuum, lp.inner_single_left]
  simp

theorem bareVacuumEnergy_eq_compensation {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) :
    bareVacuumEnergy hCE z q = q ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 := by
  unfold bareVacuumEnergy
  change (inner ℂ ((domainVacuum hCE : (freeEnergy hCE).domain) : Carrier)
    (hamiltonian hCE z q (domainVacuum hCE))).re = _
  rw [hamiltonian_expectation hCE z q (domainVacuum hCE)]
  rw [energyMoment_eq_inner, freeEnergy_vacuum, inner_zero_right,
    Complex.zero_re, zero_add]
  change q * (inner ℂ vacuum (sourceFieldValue hCE z vacuum
      (freeEnergy_hasFiniteEnergy hCE (domainVacuum hCE)))).re +
    compensation hCE z q * ‖vacuum‖ ^ 2 = _
  rw [vacuum_source_orthogonal hCE z, Complex.zero_re, mul_zero, zero_add]
  simp only [compensation, vacuum_norm, one_pow, mul_one]

theorem bareVacuumEnergy_second_difference {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q h : ℝ) :
    bareVacuumEnergy hCE z (q + h) + bareVacuumEnergy hCE z (q - h) -
      2 * bareVacuumEnergy hCE z q =
      2 * h ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 := by
  rw [bareVacuumEnergy_eq_compensation, bareVacuumEnergy_eq_compensation,
    bareVacuumEnergy_eq_compensation]
  ring

theorem bareVacuumEnergy_second_difference_pos {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q h : ℝ) (hh : h ≠ 0)
    (hz : sqrtOnePhoton hCE z ≠ 0) :
    0 < bareVacuumEnergy hCE z (q + h) + bareVacuumEnergy hCE z (q - h) -
      2 * bareVacuumEnergy hCE z q := by
  rw [bareVacuumEnergy_second_difference]
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  have hz2 : 0 < ‖sqrtOnePhoton hCE z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  positivity

theorem bare_curvature_and_dressed_zero {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q h : ℝ) :
    bareVacuumEnergy hCE z (q + h) + bareVacuumEnergy hCE z (q - h) -
        2 * bareVacuumEnergy hCE z q =
        2 * h ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 ∧
      (∀ r : ℝ, ∃ ψ : (hamiltonian hCE z r).domain,
        ‖(ψ : Carrier)‖ = 1 ∧ hamiltonian hCE z r ψ = 0 ∧
        ∀ φ : (hamiltonian hCE z r).domain,
          0 ≤ (inner ℂ (φ : Carrier) (hamiltonian hCE z r φ)).re) := by
  constructor
  · exact bareVacuumEnergy_second_difference hCE z q h
  · intro r
    exact exists_normalized_ground hCE z r

end
end RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaInteractingResponseBridgeProbe
