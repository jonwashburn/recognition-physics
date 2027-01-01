import RecognitionPhysics.Derivation.Foundation.NativePhotonSourceResolvent
import RecognitionPhysics.Derivation.Foundation.NativePhotonNeumannPerturbation

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSourceHamiltonian

open LinearPMap
open NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonAnnihilationEnergy NativePhotonFockEnergyBounds
open NativePhotonFieldRelativeBound NativePhotonFreeResolvent
open NativePhotonSourceResolvent NativePhotonNeumannPerturbation
open scoped InnerProductSpace
noncomputable section

local instance : NormedSpace ℂ Carrier := inferInstance

set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℂ (Carrier →L[ℂ] Carrier) := inferInstance

def compensation {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) : ℝ :=
  q ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2

theorem compensation_nonneg {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) :
    0 ≤ compensation hCE z q := mul_nonneg (sq_nonneg q) (sq_nonneg _)

def sourcePerturbation {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) :
    (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
  (q : ℂ) • sourceFieldOnFree hCE z +
    (compensation hCE z q : ℂ) • (freeEnergy hCE).domain.subtype

theorem sourcePerturbation_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : (freeEnergy hCE).domain) :
    sourcePerturbation hCE z q ψ = (q : ℂ) • sourceFieldOnFree hCE z ψ +
      (compensation hCE z q : ℂ) • (ψ : Carrier) := rfl

theorem sourcePerturbation_symmetric {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ φ : (freeEnergy hCE).domain) :
    inner ℂ (sourcePerturbation hCE z q ψ) (φ : Carrier) =
      inner ℂ (ψ : Carrier) (sourcePerturbation hCE z q φ) := by
  rw [sourcePerturbation_apply, sourcePerturbation_apply]
  simp only [inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, sourceFieldOnFree_symmetric hCE z ψ φ]

theorem freeEnergy_isFormalAdjoint {CE : ℝ} (hCE : 0 ≤ CE) :
    (freeEnergy hCE).IsFormalAdjoint (freeEnergy hCE) :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isFormalAdjoint_self
    (energy hCE) (energy_isSelfAdjoint hCE)

def hamiltonian {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) :
    Carrier →ₗ.[ℂ] Carrier :=
  perturbed (freeEnergy hCE) (sourcePerturbation hCE z q)

theorem hamiltonian_domain {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) :
    (hamiltonian hCE z q).domain = (freeEnergy hCE).domain := rfl

theorem hamiltonian_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : (freeEnergy hCE).domain) :
    hamiltonian hCE z q ψ = freeEnergy hCE ψ + (q : ℂ) • sourceFieldOnFree hCE z ψ +
      (compensation hCE z q : ℂ) • (ψ : Carrier) := by
  change freeEnergy hCE ψ + ((q : ℂ) • sourceFieldOnFree hCE z ψ +
    (compensation hCE z q : ℂ) • (ψ : Carrier)) = _
  exact (add_assoc _ _ _).symm

theorem hamiltonian_denseDomain {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) : Dense ((hamiltonian hCE z q).domain : Set Carrier) :=
  freeEnergy_denseDomain hCE

theorem hamiltonian_isFormalAdjoint {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) :
    (hamiltonian hCE z q).IsFormalAdjoint (hamiltonian hCE z q) :=
  perturbed_isFormalAdjoint (freeEnergy hCE) (sourcePerturbation hCE z q)
    (freeEnergy_isFormalAdjoint hCE) (sourcePerturbation_symmetric hCE z q)

theorem smallness_parameters (a c d e : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ r : ℝ, 0 < r ∧
      a * (2 * ε + (d + e / ε) * r⁻¹) + c * r⁻¹ < 1 := by
  let ε : ℝ := 1 / (8 * (a + 1))
  have hden : 0 < 8 * (a + 1) := by positivity
  have hε : 0 < ε := one_div_pos.mpr hden
  let C : ℝ := d + e / ε
  have hC : 0 ≤ C := add_nonneg hd (div_nonneg he hε.le)
  let b : ℝ := a * C + c
  have hb : 0 ≤ b := add_nonneg (mul_nonneg ha hC) hc
  let r : ℝ := 4 * b + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hfirst : 2 * a * ε < 1 / 4 := by
    change 2 * a * (1 / (8 * (a + 1))) < 1 / 4
    rw [mul_one_div]
    apply (div_lt_iff₀ hden).mpr
    nlinarith
  have hsecond : b * r⁻¹ < 1 / 4 := by
    change b / r < 1 / 4
    apply (div_lt_iff₀ hr).mpr
    dsimp [r]
    nlinarith
  refine ⟨ε, hε, r, hr, ?_⟩
  change a * (2 * ε + C * r⁻¹) + c * r⁻¹ < 1
  have heq : a * (2 * ε + C * r⁻¹) + c * r⁻¹ = 2 * a * ε + b * r⁻¹ := by
    dsimp [b]
    ring
  rw [heq]
  linarith

def perturbationResolvent {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q r : ℝ) (hr : 0 < r) : Carrier →L[ℂ] Carrier :=
  (q : ℂ) • sourceResolvent hCE z r hr +
    (compensation hCE z q : ℂ) • freeResolvent hCE r hr

theorem perturbationResolvent_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    perturbationResolvent hCE z q r hr ψ = sourcePerturbation hCE z q
      ⟨freeResolvent hCE r hr ψ, freeResolvent_mem_domain hCE r hr ψ⟩ := by
  change (q : ℂ) • sourceResolvent hCE z r hr ψ +
    (compensation hCE z q : ℂ) • freeResolvent hCE r hr ψ =
    (q : ℂ) • sourceFieldOnFree hCE z
      ⟨freeResolvent hCE r hr ψ, freeResolvent_mem_domain hCE r hr ψ⟩ +
    (compensation hCE z q : ℂ) • freeResolvent hCE r hr ψ
  rw [sourceResolvent_apply]

theorem perturbationResolvent_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ‖perturbationResolvent hCE z q r hr‖ ≤
      |q| * (2 * ε + (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε) * r⁻¹) +
      compensation hCE z q * r⁻¹ := by
  change ‖(q : ℂ) • sourceResolvent hCE z r hr +
    (compensation hCE z q : ℂ) • freeResolvent hCE r hr‖ ≤ _
  calc
    ‖(q : ℂ) • sourceResolvent hCE z r hr +
        (compensation hCE z q : ℂ) • freeResolvent hCE r hr‖ ≤
        ‖(q : ℂ) • sourceResolvent hCE z r hr‖ +
          ‖(compensation hCE z q : ℂ) • freeResolvent hCE r hr‖ := norm_add_le _ _
    _ = |q| * ‖sourceResolvent hCE z r hr‖ +
        compensation hCE z q * ‖freeResolvent hCE r hr‖ := by
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_of_nonneg (compensation_nonneg hCE z q)]
    _ ≤ |q| * (2 * ε + (‖energy hCE 1 z‖ + ‖sqrtOnePhoton hCE z‖ ^ 2 / ε) * r⁻¹) +
        compensation hCE z q * r⁻¹ :=
      add_le_add (mul_le_mul_of_nonneg_left
        (sourceResolvent_norm_le hCE z r hr ε hε) (abs_nonneg q))
        (mul_le_mul_of_nonneg_left (freeResolvent_opNorm_le hCE r hr)
          (compensation_nonneg hCE z q))

theorem hamiltonian_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) : IsSelfAdjoint (hamiltonian hCE z q) := by
  obtain ⟨ε, hε, r, hr, hsmall⟩ := smallness_parameters
    |q| (compensation hCE z q) ‖energy hCE 1 z‖ (‖sqrtOnePhoton hCE z‖ ^ 2)
    (abs_nonneg q) (compensation_nonneg hCE z q) (norm_nonneg _) (sq_nonneg _)
  have hT : ‖perturbationResolvent hCE z q r hr‖ < 1 :=
    (perturbationResolvent_norm_le hCE z q r hr ε hε).trans_lt hsmall
  change IsSelfAdjoint (perturbed (freeEnergy hCE) (sourcePerturbation hCE z q))
  exact perturbed_isSelfAdjoint (freeEnergy hCE) (sourcePerturbation hCE z q)
    (freeEnergy_denseDomain hCE) (freeEnergy_isFormalAdjoint hCE)
    (sourcePerturbation_symmetric hCE z q) (freeResolvent hCE r hr)
    (freeResolvent_mem_domain hCE r hr) r
    (fun ψ => by rw [freeEnergy_freeResolvent, sub_add_cancel])
    (perturbationResolvent hCE z q r hr) (perturbationResolvent_apply hCE z q r hr) hT

theorem hamiltonian_isClosed {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) : (hamiltonian hCE z q).IsClosed :=
  (hamiltonian_isSelfAdjoint hCE z q).isClosed

theorem hamiltonian_expectation {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : (freeEnergy hCE).domain) :
    (inner ℂ (ψ : Carrier) (hamiltonian hCE z q ψ)).re =
      energyMoment hCE (ψ : Carrier) +
      q * (inner ℂ (ψ : Carrier) (sourceFieldValue hCE z (ψ : Carrier)
        (freeEnergy_hasFiniteEnergy hCE ψ))).re +
      compensation hCE z q * ‖(ψ : Carrier)‖ ^ 2 := by
  calc
    (inner ℂ (ψ : Carrier) (hamiltonian hCE z q ψ)).re =
        (inner ℂ (ψ : Carrier) (freeEnergy hCE ψ)).re +
        q * (inner ℂ (ψ : Carrier) (sourceFieldOnFree hCE z ψ)).re +
        compensation hCE z q * ‖(ψ : Carrier)‖ ^ 2 := by
      rw [hamiltonian_apply]
      simp only [inner_add_right, inner_smul_right, Complex.add_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      have hself : (inner ℂ (ψ : Carrier) (ψ : Carrier)).re = ‖(ψ : Carrier)‖ ^ 2 := by
        simpa only [RCLike.re_eq_complex_re] using
          (norm_sq_eq_re_inner (𝕜 := ℂ) (ψ : Carrier)).symm
      rw [hself]
    _ = energyMoment hCE (ψ : Carrier) +
        q * (inner ℂ (ψ : Carrier) (sourceFieldValue hCE z (ψ : Carrier)
          (freeEnergy_hasFiniteEnergy hCE ψ))).re +
        compensation hCE z q * ‖(ψ : Carrier)‖ ^ 2 := by
      rw [energyMoment_eq_inner, sourceFieldOnFree_apply]

theorem hamiltonian_nonneg {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : (hamiltonian hCE z q).domain) :
    0 ≤ (inner ℂ (ψ : Carrier) (hamiltonian hCE z q ψ)).re := by
  rw [hamiltonian_expectation]
  change 0 ≤ energyMoment hCE (ψ : Carrier) +
    q * (inner ℂ (ψ : Carrier) (sourceFieldValue hCE z (ψ : Carrier)
      (freeEnergy_hasFiniteEnergy hCE ψ))).re +
    q ^ 2 * ‖sqrtOnePhoton hCE z‖ ^ 2 * ‖(ψ : Carrier)‖ ^ 2
  exact sourceFieldValue_compensated_nonneg hCE z q (ψ : Carrier)
    (freeEnergy_hasFiniteEnergy hCE ψ)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonSourceHamiltonian
