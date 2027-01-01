import RecognitionPhysics.Derivation.Foundation.NativePhotonCoherentExpectation
import RecognitionPhysics.Derivation.Foundation.NativeReactivatedHilbertEnergy

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledEnergy

open Matrix NativePhotonPhysicalField NativePhotonSourceHamiltonian
open NativeReactivatedHilbertLift NativeReactivatedHilbertEnergy
open scoped BigOperators InnerProductSpace ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

abbrev Domain {CE : ℝ} (hCE : 0 ≤ CE) := ι → (freeEnergy hCE).domain

def value {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (K : Matrix ι ι ℂ) (q ℓ : ι → ℝ) (ψ : Domain (ι := ι) hCE) : ι → Carrier :=
  fun i => (∑ j, K i j • (ψ j : Carrier)) +
    hamiltonian hCE z (q i) ⟨(ψ i : Carrier), (ψ i).property⟩ +
    (ℓ i : ℂ) • (ψ i : Carrier)

def expectation {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (K : Matrix ι ι ℂ) (q ℓ : ι → ℝ) (ψ : Domain (ι := ι) hCE) : ℝ :=
  (∑ i, inner ℂ (ψ i : Carrier) (value hCE z K q ℓ ψ i)).re

theorem expectation_eq {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (K : Matrix ι ι ℂ) (q ℓ : ι → ℝ) (ψ : Domain (ι := ι) hCE) :
    expectation hCE z K q ℓ ψ =
      NativeReactivatedHilbertEnergy.energy K (fun i => (ψ i : Carrier)) +
      (∑ i, (inner ℂ (ψ i : Carrier)
        (hamiltonian hCE z (q i) ⟨(ψ i : Carrier), (ψ i).property⟩)).re) +
      ∑ i, ℓ i * ‖(ψ i : Carrier)‖ ^ 2 := by
  have hs (i : ι) :
      (inner ℂ (ψ i : Carrier) ((ℓ i : ℂ) • (ψ i : Carrier))).re =
        ℓ i * ‖(ψ i : Carrier)‖ ^ 2 := by
    rw [inner_smul_right]
    have hn : (inner ℂ (ψ i : Carrier) (ψ i : Carrier)).re =
        ‖(ψ i : Carrier)‖ ^ 2 := by
      simpa only [RCLike.re_eq_complex_re] using
        (norm_sq_eq_re_inner (𝕜 := ℂ) (ψ i : Carrier)).symm
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hn]
  simp only [expectation, value, NativeReactivatedHilbertEnergy.energy,
    inner_add_right, Complex.re_sum, Complex.add_re, Finset.sum_add_distrib, hs]

theorem expectation_lower_bound {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (K : Matrix ι ι ℂ) (q ℓ : ι → ℝ) (E : ℝ)
    (hK : (K - (E : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    (hℓ : ∀ i, 0 ≤ ℓ i) (ψ : Domain (ι := ι) hCE) :
    E * (∑ i, ‖(ψ i : Carrier)‖ ^ 2) ≤ expectation hCE z K q ℓ ψ := by
  have hnative := posSemidef_hilbert_quadratic_nonneg hK (fun i => (ψ i : Carrier))
  change 0 ≤ NativeReactivatedHilbertEnergy.energy
    (K - (E : ℂ) • (1 : Matrix ι ι ℂ)) (fun i => (ψ i : Carrier)) at hnative
  rw [energy_sub, energy_real_smul, energy_one] at hnative
  have hfield : 0 ≤ ∑ i, (inner ℂ (ψ i : Carrier)
      (hamiltonian hCE z (q i) ⟨(ψ i : Carrier), (ψ i).property⟩)).re := by
    exact Finset.sum_nonneg fun i _ =>
      hamiltonian_nonneg hCE z (q i) ⟨(ψ i : Carrier), (ψ i).property⟩
  have hlong : 0 ≤ ∑ i, ℓ i * ‖(ψ i : Carrier)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  rw [expectation_eq]
  linarith

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledEnergy
