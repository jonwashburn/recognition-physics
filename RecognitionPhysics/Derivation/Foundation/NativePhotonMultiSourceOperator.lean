import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonMultiSourceOperator

open NativePhotonPhysicalField NativePhotonSourceHamiltonian
open NativePhotonCoupledOperator NativePhotonWeightedInsertion
open NativeReactivatedHilbertEnergy NativeReactivatedHilbertLift
open scoped BigOperators InnerProductSpace ComplexOrder
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℂ (Sector 1) := inferInstance
local instance : NormedSpace ℂ (CoupledCarrier ι) := inferInstance

def diagonal {CE : ℝ} (hCE : 0 ≤ CE)
    (z : ι → Sector 1) (ℓ : ι → ℝ) :
    CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι :=
  productOperator (fun i => componentOperator hCE (z i) 1 (ℓ i))

theorem diagonal_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE)
    (z : ι → Sector 1) (ℓ : ι → ℝ) :
    IsSelfAdjoint (diagonal hCE z ℓ) :=
  productOperator_isSelfAdjoint _
    (fun i => componentOperator_isSelfAdjoint hCE (z i) 1 (ℓ i))

def operator {CE : ℝ} (hCE : 0 ≤ CE) (z : ι → Sector 1)
    (K : Matrix ι ι ℂ) (ℓ : ι → ℝ) :
    CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι :=
  boundedPerturb (diagonal hCE z ℓ) (matrixLift K)

@[simp] theorem operator_mem_domain {CE : ℝ} (hCE : 0 ≤ CE)
    (z : ι → Sector 1) (K : Matrix ι ι ℂ) (ℓ : ι → ℝ)
    (x : CoupledCarrier ι) :
    x ∈ (operator hCE z K ℓ).domain ↔
      ∀ i, x i ∈ (freeEnergy hCE).domain := Iff.rfl

theorem operator_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE)
    (z : ι → Sector 1) (K : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (ℓ : ι → ℝ) :
    IsSelfAdjoint (operator hCE z K ℓ) :=
  boundedPerturb_isSelfAdjoint _ (diagonal_isSelfAdjoint hCE z ℓ)
    _ (matrixLift_symmetric K hK)

theorem operator_denseDomain {CE : ℝ} (hCE : 0 ≤ CE)
    (z : ι → Sector 1) (K : Matrix ι ι ℂ) (ℓ : ι → ℝ) :
    Dense ((operator hCE z K ℓ).domain : Set (CoupledCarrier ι)) :=
  (diagonal_isSelfAdjoint hCE z ℓ).dense_domain

theorem operator_isClosed {CE : ℝ} (hCE : 0 ≤ CE)
    (z : ι → Sector 1) (K : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (ℓ : ι → ℝ) :
    (operator hCE z K ℓ).IsClosed :=
  (operator_isSelfAdjoint hCE z K hK ℓ).isClosed

theorem operator_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (z : ι → Sector 1) (K : Matrix ι ι ℂ) (ℓ : ι → ℝ)
    (u : (operator hCE z K ℓ).domain) (i : ι) :
    operator hCE z K ℓ u i =
      (∑ j, K i j • (u : CoupledCarrier ι) j) +
      hamiltonian hCE (z i) 1
        ⟨(u : CoupledCarrier ι) i, u.property i⟩ +
      (ℓ i : ℂ) • (u : CoupledCarrier ι) i := by
  change (hamiltonian hCE (z i) 1
      ⟨(u : CoupledCarrier ι) i, u.property i⟩ +
      (ℓ i : ℂ) • (u : CoupledCarrier ι) i) +
      matrixLift K (u : CoupledCarrier ι) i = _
  rw [matrixLift_apply]
  abel

theorem operator_expectation {CE : ℝ} (hCE : 0 ≤ CE)
    (z : ι → Sector 1) (K : Matrix ι ι ℂ) (ℓ : ι → ℝ)
    (u : (operator hCE z K ℓ).domain) :
    (inner ℂ (u : CoupledCarrier ι) (operator hCE z K ℓ u)).re =
      NativeReactivatedHilbertEnergy.energy K (fun i => (u : CoupledCarrier ι) i) +
      (∑ i, (inner ℂ ((u : CoupledCarrier ι) i)
        (hamiltonian hCE (z i) 1
          ⟨(u : CoupledCarrier ι) i, u.property i⟩)).re) +
      ∑ i, ℓ i * ‖(u : CoupledCarrier ι) i‖ ^ 2 := by
  have hs (i : ι) :
      (inner ℂ ((u : CoupledCarrier ι) i)
        ((ℓ i : ℂ) • (u : CoupledCarrier ι) i)).re =
        ℓ i * ‖(u : CoupledCarrier ι) i‖ ^ 2 := by
    rw [inner_smul_right]
    have hn : (inner ℂ ((u : CoupledCarrier ι) i)
        ((u : CoupledCarrier ι) i)).re = ‖(u : CoupledCarrier ι) i‖ ^ 2 := by
      simpa only [RCLike.re_eq_complex_re] using
        (norm_sq_eq_re_inner (𝕜 := ℂ) ((u : CoupledCarrier ι) i)).symm
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hn]
  rw [PiLp.inner_apply]
  simp only [operator_apply, NativeReactivatedHilbertEnergy.energy,
    inner_add_right, Complex.re_sum, Complex.add_re, Finset.sum_add_distrib, hs]

theorem operator_lower_bound {CE : ℝ} (hCE : 0 ≤ CE)
    (z : ι → Sector 1) (K : Matrix ι ι ℂ) (ℓ : ι → ℝ) (E : ℝ)
    (hK : (K - (E : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    (hℓ : ∀ i, 0 ≤ ℓ i) (u : (operator hCE z K ℓ).domain) :
    E * ‖(u : CoupledCarrier ι)‖ ^ 2 ≤
      (inner ℂ (u : CoupledCarrier ι) (operator hCE z K ℓ u)).re := by
  have hn := posSemidef_hilbert_quadratic_nonneg hK
    (fun i => (u : CoupledCarrier ι) i)
  change 0 ≤ NativeReactivatedHilbertEnergy.energy
    (K - (E : ℂ) • (1 : Matrix ι ι ℂ))
    (fun i => (u : CoupledCarrier ι) i) at hn
  rw [energy_sub, energy_real_smul, energy_one] at hn
  have hf : 0 ≤ ∑ i, (inner ℂ ((u : CoupledCarrier ι) i)
      (hamiltonian hCE (z i) 1
        ⟨(u : CoupledCarrier ι) i, u.property i⟩)).re :=
    Finset.sum_nonneg fun i _ => hamiltonian_nonneg hCE (z i) 1 _
  have hl : 0 ≤ ∑ i, ℓ i * ‖(u : CoupledCarrier ι) i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  rw [operator_expectation, PiLp.norm_sq_eq_of_L2]
  linarith

def pairProfile (zA zD : Sector 1) (qA qD : ℝ) : Sector 1 :=
  (qA : ℂ) • zA + (qD : ℂ) • zD

def recoilCross {CE : ℝ} (hCE : 0 ≤ CE) (zA zD : Sector 1) : ℝ :=
  2 * (inner ℂ (sqrtOnePhoton hCE zA) (sqrtOnePhoton hCE zD)).re

theorem pair_compensation {CE : ℝ} (hCE : 0 ≤ CE)
    (zA zD : Sector 1) (qA qD : ℝ) :
    compensation hCE (pairProfile zA zD qA qD) 1 =
      compensation hCE zA qA + compensation hCE zD qD +
      qA * qD * recoilCross hCE zA zD := by
  simp only [compensation, pairProfile, map_add, map_smul, one_pow, one_mul]
  rw [norm_add_sq (𝕜 := ℂ)]
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero, recoilCross]
  ring

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonMultiSourceOperator
