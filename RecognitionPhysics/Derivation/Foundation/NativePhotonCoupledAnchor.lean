import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledEnergy

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledAnchor

open Matrix NativePhotonPhysicalField NativePhotonSourceHamiltonian
open NativePhotonCoupledEnergy NativeReactivatedHilbertEnergy
open scoped BigOperators InnerProductSpace ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedSpace ℂ Carrier := inferInstance

theorem gap_controls_native_complement {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (K P : Matrix ι ι ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (q ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (E gap : ℝ)
    (hgap : (K - (E : ℂ) • (1 : Matrix ι ι ℂ) -
      (gap : ℂ) • ((1 : Matrix ι ι ℂ) - P)).PosSemidef)
    (ψ : Domain (ι := ι) hCE) :
    gap * (∑ i, ‖∑ j, ((1 : Matrix ι ι ℂ) - P) i j • (ψ j : Carrier)‖ ^ 2) ≤
      expectation hCE z K q ℓ ψ - E * ∑ i, ‖(ψ i : Carrier)‖ ^ 2 := by
  have hg := gap_controls_complement K P hP hP2 E gap hgap
    (fun i => (ψ i : Carrier))
  have hf : 0 ≤ ∑ i, (inner ℂ (ψ i : Carrier)
      (hamiltonian hCE z (q i) ⟨(ψ i : Carrier), (ψ i).property⟩)).re :=
    Finset.sum_nonneg fun i _ =>
      hamiltonian_nonneg hCE z (q i) ⟨(ψ i : Carrier), (ψ i).property⟩
  have hl : 0 ≤ ∑ i, ℓ i * ‖(ψ i : Carrier)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  rw [expectation_eq]
  linarith

theorem native_complement_le_of_trial_bound {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1)
    (K P : Matrix ι ι ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (q ℓ : ι → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (E gap δ : ℝ) (hpos : 0 < gap)
    (hgap : (K - (E : ℂ) • (1 : Matrix ι ι ℂ) -
      (gap : ℂ) • ((1 : Matrix ι ι ℂ) - P)).PosSemidef)
    (ψ : Domain (ι := ι) hCE) (hn : (∑ i, ‖(ψ i : Carrier)‖ ^ 2) = 1)
    (htrial : expectation hCE z K q ℓ ψ ≤ E + δ) :
    (∑ i, ‖∑ j, ((1 : Matrix ι ι ℂ) - P) i j • (ψ j : Carrier)‖ ^ 2) ≤
      δ / gap := by
  have hg := gap_controls_native_complement hCE z K P hP hP2 q ℓ hℓ E gap hgap ψ
  rw [hn, mul_one] at hg
  apply (le_div_iff₀ hpos).2
  nlinarith

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledAnchor
