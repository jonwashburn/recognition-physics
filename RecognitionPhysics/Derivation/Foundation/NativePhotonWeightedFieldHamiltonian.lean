import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedFieldHamiltonian

open LinearPMap
open NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonWeightedInsertion NativePhotonAnnihilationEnergy
open NativePhotonFockEnergyBounds NativePhotonFieldRelativeBound
open NativePhotonFreeResolvent NativePhotonSourceResolvent
open NativePhotonSourceHamiltonian NativePhotonNeumannPerturbation
open NativePhotonCoupledOperator
open scoped InnerProductSpace
noncomputable section

local instance : NormedSpace ℂ Carrier := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℂ (Carrier →L[ℂ] Carrier) := inferInstance

def creationOnFree {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1) :
    (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
  (creation (sqrtOnePhoton hCE h)).toFun.comp
    (Submodule.inclusion (by
      intro ψ hψ
      exact finiteEnergy_mem_creation hCE h ψ
        (freeEnergy_hasFiniteEnergy hCE ⟨ψ, hψ⟩)))

def annihilationOnFree {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1) :
    (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
  (annihilation (sqrtOnePhoton hCE h)).toFun.comp
    (Submodule.inclusion (by
      intro ψ hψ
      exact finiteEnergy_mem_annihilation hCE h ψ
        (freeEnergy_hasFiniteEnergy hCE ⟨ψ, hψ⟩)))

def fieldOnFree {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1) :
    (freeEnergy hCE).domain →ₗ[ℂ] Carrier :=
  creationOnFree hCE h + annihilationOnFree hCE h

theorem fieldOnFree_apply {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (ψ : (freeEnergy hCE).domain) :
    fieldOnFree hCE h ψ = fieldValue hCE h (ψ : Carrier)
      (freeEnergy_hasFiniteEnergy hCE ψ) := rfl

theorem fieldOnFree_sqrtOnePhoton {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) :
    fieldOnFree hCE (sqrtOnePhoton hCE z) = sourceFieldOnFree hCE z := by
  ext ψ
  rw [fieldOnFree_apply, sourceFieldOnFree_apply, sourceFieldValue_eq]

theorem fieldOnFree_symmetric {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (ψ φ : (freeEnergy hCE).domain) :
    inner ℂ (fieldOnFree hCE h ψ) (φ : Carrier) =
      inner ℂ (ψ : Carrier) (fieldOnFree hCE h φ) := by
  have hpair := NativePhotonFockShift.raising_isFormalAdjoint_lowering
    (fun n => createSector n (sqrtOnePhoton hCE h))
  have hc := hpair
    ⟨(ψ : Carrier), finiteEnergy_mem_creation hCE h ψ
      (freeEnergy_hasFiniteEnergy hCE ψ)⟩
    ⟨(φ : Carrier), finiteEnergy_mem_annihilation hCE h φ
      (freeEnergy_hasFiniteEnergy hCE φ)⟩
  have ha := hpair.symm
    ⟨(ψ : Carrier), finiteEnergy_mem_annihilation hCE h ψ
      (freeEnergy_hasFiniteEnergy hCE ψ)⟩
    ⟨(φ : Carrier), finiteEnergy_mem_creation hCE h φ
      (freeEnergy_hasFiniteEnergy hCE φ)⟩
  change inner ℂ (creationOnFree hCE h ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier) (annihilationOnFree hCE h φ) at hc
  change inner ℂ (annihilationOnFree hCE h ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier) (creationOnFree hCE h φ) at ha
  change inner ℂ
    (creationOnFree hCE h ψ + annihilationOnFree hCE h ψ) (φ : Carrier) =
    inner ℂ (ψ : Carrier)
      (creationOnFree hCE h φ + annihilationOnFree hCE h φ)
  rw [inner_add_left, inner_add_right, hc, ha, add_comm]

theorem fieldOnFree_norm_le {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (ψ : (freeEnergy hCE).domain) (ε : ℝ) (hε : 0 < ε) :
    ‖fieldOnFree hCE h ψ‖ ≤ ε * ‖freeEnergy hCE ψ‖ +
      (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / ε) * ‖(ψ : Carrier)‖ := by
  have hy := two_mul_sqrt_le (energyMoment hCE (ψ : Carrier))
    ‖(ψ : Carrier)‖ ‖freeEnergy hCE ψ‖ ‖h‖ ε
    (energyMoment_nonneg hCE (ψ : Carrier))
    (norm_nonneg _) (norm_nonneg _) hε (energyMoment_le_norm_product hCE ψ)
  have hf := fieldValue_norm_le hCE h (ψ : Carrier)
    (freeEnergy_hasFiniteEnergy hCE ψ)
  rw [← fieldOnFree_apply] at hf
  calc
    ‖fieldOnFree hCE h ψ‖ ≤ ‖sqrtOnePhoton hCE h‖ * ‖(ψ : Carrier)‖ +
        2 * (‖h‖ * Real.sqrt (energyMoment hCE (ψ : Carrier))) := hf
    _ ≤ ‖sqrtOnePhoton hCE h‖ * ‖(ψ : Carrier)‖ +
        (ε * ‖freeEnergy hCE ψ‖ + (‖h‖ ^ 2 / ε) * ‖(ψ : Carrier)‖) :=
      add_le_add (le_refl _) hy
    _ = _ := by ring

def fieldResolventLinear {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (r : ℝ) (hr : 0 < r) : Carrier →ₗ[ℂ] Carrier :=
  LinearMap.comp
    (M₁ := Carrier) (M₂ := (freeEnergy hCE).domain) (M₃ := Carrier)
    (σ₁₂ := RingHom.id ℂ) (σ₂₃ := RingHom.id ℂ) (σ₁₃ := RingHom.id ℂ)
    (fieldOnFree hCE h) (freeResolventOnDomain hCE r hr)

theorem fieldResolventLinear_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε)
    (ψ : Carrier) :
    ‖fieldResolventLinear hCE h r hr ψ‖ ≤
      (2 * ε + (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / ε) * r⁻¹) * ‖ψ‖ := by
  let C : ℝ := ‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / ε
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _)
    (div_nonneg (sq_nonneg _) hε.le)
  have hb := fieldOnFree_norm_le hCE h (freeResolventOnDomain hCE r hr ψ) ε hε
  change ‖fieldResolventLinear hCE h r hr ψ‖ ≤
    ε * ‖freeEnergy hCE ⟨freeResolvent hCE r hr ψ,
      freeResolvent_mem_domain hCE r hr ψ⟩‖ + C * ‖freeResolvent hCE r hr ψ‖ at hb
  calc
    ‖fieldResolventLinear hCE h r hr ψ‖ ≤
        ε * ‖freeEnergy hCE ⟨freeResolvent hCE r hr ψ,
          freeResolvent_mem_domain hCE r hr ψ⟩‖ + C * ‖freeResolvent hCE r hr ψ‖ := hb
    _ ≤ ε * (2 * ‖ψ‖) + C * (r⁻¹ * ‖ψ‖) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (freeEnergy_freeResolvent_norm_le hCE r hr ψ) hε.le)
        (mul_le_mul_of_nonneg_left (freeResolvent_norm_le hCE r hr ψ) hC)
    _ = _ := by dsimp [C]; ring

def fieldResolvent {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (r : ℝ) (hr : 0 < r) : Carrier →L[ℂ] Carrier :=
  (fieldResolventLinear hCE h r hr).mkContinuous
    (2 * 1 + (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / 1) * r⁻¹)
    (fieldResolventLinear_norm_le hCE h r hr 1 zero_lt_one)

theorem fieldResolvent_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (r : ℝ) (hr : 0 < r) (ψ : Carrier) :
    fieldResolvent hCE h r hr ψ = fieldOnFree hCE h
      ⟨freeResolvent hCE r hr ψ, freeResolvent_mem_domain hCE r hr ψ⟩ := rfl

theorem fieldResolvent_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ‖fieldResolvent hCE h r hr‖ ≤
      2 * ε + (‖sqrtOnePhoton hCE h‖ + ‖h‖ ^ 2 / ε) * r⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact add_nonneg (mul_nonneg (by norm_num) hε.le)
      (mul_nonneg (add_nonneg (norm_nonneg _)
        (div_nonneg (sq_nonneg _) hε.le)) (inv_nonneg.mpr hr.le))
  · exact fieldResolventLinear_norm_le hCE h r hr ε hε

def hamiltonian {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1) :
    Carrier →ₗ.[ℂ] Carrier :=
  perturbed (freeEnergy hCE) (fieldOnFree hCE h)

@[simp] theorem hamiltonian_domain {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1) :
    (hamiltonian hCE h).domain = (freeEnergy hCE).domain := rfl

theorem hamiltonian_apply {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1)
    (ψ : (freeEnergy hCE).domain) :
    hamiltonian hCE h ψ = freeEnergy hCE ψ + fieldOnFree hCE h ψ := rfl

theorem hamiltonian_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1) :
    IsSelfAdjoint (hamiltonian hCE h) := by
  obtain ⟨ε, hε, r, hr, hsmall⟩ := smallness_parameters
    1 0 ‖sqrtOnePhoton hCE h‖ (‖h‖ ^ 2)
    (by norm_num) (by norm_num) (norm_nonneg _) (sq_nonneg _)
  have hT : ‖fieldResolvent hCE h r hr‖ < 1 :=
    (fieldResolvent_norm_le hCE h r hr ε hε).trans_lt (by simpa using hsmall)
  exact perturbed_isSelfAdjoint (freeEnergy hCE) (fieldOnFree hCE h)
    (freeEnergy_denseDomain hCE) (freeEnergy_isFormalAdjoint hCE)
    (fieldOnFree_symmetric hCE h) (freeResolvent hCE r hr)
    (freeResolvent_mem_domain hCE r hr) r
    (fun ψ => by rw [freeEnergy_freeResolvent, sub_add_cancel])
    (fieldResolvent hCE h r hr) (fieldResolvent_apply hCE h r hr) hT

def diagonalPlusBounded {ι : Type*} [Fintype ι] [DecidableEq ι]
    {CE : ℝ} (hCE : 0 ≤ CE) (h : ι → Sector 1)
    (V : CoupledCarrier ι →L[ℂ] CoupledCarrier ι) :
    CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι :=
  boundedPerturb (productOperator (fun i => hamiltonian hCE (h i))) V

@[simp] theorem diagonalPlusBounded_mem_domain
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {CE : ℝ} (hCE : 0 ≤ CE) (h : ι → Sector 1)
    (V : CoupledCarrier ι →L[ℂ] CoupledCarrier ι) (ψ : CoupledCarrier ι) :
    ψ ∈ (diagonalPlusBounded hCE h V).domain ↔
      ∀ i, ψ i ∈ (freeEnergy hCE).domain := Iff.rfl

theorem diagonalPlusBounded_isSelfAdjoint
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {CE : ℝ} (hCE : 0 ≤ CE) (h : ι → Sector 1)
    (V : CoupledCarrier ι →L[ℂ] CoupledCarrier ι)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y)) :
    IsSelfAdjoint (diagonalPlusBounded hCE h V) :=
  boundedPerturb_isSelfAdjoint _
    (productOperator_isSelfAdjoint _ (fun i => hamiltonian_isSelfAdjoint hCE (h i))) V hV

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedFieldHamiltonian
