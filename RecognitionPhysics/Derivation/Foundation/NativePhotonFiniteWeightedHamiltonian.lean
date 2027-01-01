import RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedFieldHamiltonian

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteWeightedHamiltonian

open LinearPMap
open NativePhotonPhysicalField NativePhotonWeightedInsertion
open NativePhotonFreeResolvent NativePhotonSourceHamiltonian
open NativePhotonNeumannPerturbation NativePhotonCoupledOperator
open NativePhotonWeightedFieldHamiltonian
open scoped BigOperators InnerProductSpace
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

section FiniteLift
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def liftBounded (L : E →L[ℂ] E) : HilbertProduct ι E →L[ℂ] HilbertProduct ι E :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      L.comp (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => E) i))

@[simp] theorem liftBounded_apply (L : E →L[ℂ] E)
    (x : HilbertProduct ι E) (i : ι) : liftBounded L x i = L (x i) := by
  simp [liftBounded]

theorem liftBounded_norm_le (L : E →L[ℂ] E)
    (C : ℝ) (hC : 0 ≤ C) (hL : ∀ x, ‖L x‖ ≤ C * ‖x‖)
    (x : HilbertProduct ι E) : ‖liftBounded L x‖ ≤ C * ‖x‖ := by
  have hs : ‖liftBounded L x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [liftBounded_apply]
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg (L (x i))) (hL (x i)) 2
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hC (norm_nonneg _))
  simpa only [← pow_two] using hs

theorem liftBounded_opNorm_le (L : E →L[ℂ] E) :
    ‖liftBounded (ι := ι) L‖ ≤ ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound (liftBounded (ι := ι) L) (norm_nonneg _)
    (liftBounded_norm_le L ‖L‖ (norm_nonneg _) L.le_opNorm)

private theorem finite_comp_sum_norm_le {κ : Type*} [Fintype κ]
    (M L : κ → E →L[ℂ] E) (C : ℝ) (hL : ∀ k, ‖L k‖ ≤ C) :
    ‖∑ k, (M k).comp (L k)‖ ≤ (∑ k, ‖M k‖) * C := by
  calc
    ‖∑ k, (M k).comp (L k)‖ ≤ ∑ k, ‖(M k).comp (L k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k, ‖M k‖ * C := by
      apply Finset.sum_le_sum
      intro k hk
      exact ((M k).opNorm_comp_le (L k)).trans
        (mul_le_mul_of_nonneg_left (hL k) (norm_nonneg (M k)))
    _ = (∑ k, ‖M k‖) * C := (Finset.sum_mul _ _ _).symm

end FiniteLift

private theorem finite_resolvent_factor_le {κ : Type*} [Fintype κ]
    (d e : κ → ℝ) (hd : ∀ k, 0 ≤ d k) (he : ∀ k, 0 ≤ e k)
    (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) (k : κ) :
    2 * ε + (d k + e k / ε) * r⁻¹ ≤
      2 * ε + ((∑ j, d j) + (∑ j, e j) / ε) * r⁻¹ := by
  classical
  have hd' : d k ≤ ∑ j, d j :=
    Finset.single_le_sum (fun j _ => hd j) (Finset.mem_univ k)
  have he' : e k ≤ ∑ j, e j :=
    Finset.single_le_sum (fun j _ => he j) (Finset.mem_univ k)
  exact add_le_add (le_refl (2 * ε)) (mul_le_mul_of_nonneg_right
    (add_le_add hd' (div_le_div_of_nonneg_right he' hε.le))
    (inv_nonneg.mpr hr.le))

section ActualPhoton
variable {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ]
local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : NormedSpace ℂ (CoupledCarrier ι) := inferInstance
local instance : NormedSpace ℂ (ι → Carrier) := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℂ (CoupledCarrier ι →L[ℂ] CoupledCarrier ι) := inferInstance

def freeProduct {CE : ℝ} (hCE : 0 ≤ CE) :
    CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι :=
  productOperator (fun _ : ι => freeEnergy hCE)

def fieldProduct {CE : ℝ} (hCE : 0 ≤ CE) (h : Sector 1) :
    (freeProduct (ι := ι) hCE).domain →ₗ[ℂ] CoupledCarrier ι :=
  productLinear (fun _ : ι =>
    (⟨(freeEnergy hCE).domain, fieldOnFree hCE h⟩ : Carrier →ₗ.[ℂ] Carrier))

@[simp] theorem fieldProduct_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (h : Sector 1) (u : (freeProduct (ι := ι) hCE).domain) (i : ι) :
    fieldProduct hCE h u i =
      fieldOnFree hCE h ⟨(u : CoupledCarrier ι) i, u.property i⟩ := rfl

def blockField {CE : ℝ} (hCE : 0 ≤ CE) (S : Matrix ι ι ℂ) (h : Sector 1) :
    (freeProduct (ι := ι) hCE).domain →ₗ[ℂ] CoupledCarrier ι :=
  (matrixLift S).toLinearMap.comp (fieldProduct hCE h)

@[simp] theorem blockField_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (S : Matrix ι ι ℂ) (h : Sector 1)
    (u : (freeProduct (ι := ι) hCE).domain) (i : ι) :
    blockField hCE S h u i = ∑ j, S i j •
      fieldOnFree hCE h ⟨(u : CoupledCarrier ι) j, u.property j⟩ := by
  change matrixLift S (fieldProduct hCE h u) i = _
  simp only [matrixLift_apply, fieldProduct_apply]

theorem blockField_symmetric {CE : ℝ} (hCE : 0 ≤ CE)
    (S : Matrix ι ι ℂ) (hS : S.IsHermitian) (h : Sector 1)
    (u v : (freeProduct (ι := ι) hCE).domain) :
    inner ℂ (blockField hCE S h u) (v : CoupledCarrier ι) =
      inner ℂ (u : CoupledCarrier ι) (blockField hCE S h v) := by
  have hfield (i j : ι) :
      inner ℂ (fieldOnFree hCE h
        ⟨(u : CoupledCarrier ι) j, u.property j⟩) ((v : CoupledCarrier ι) i) =
      inner ℂ ((u : CoupledCarrier ι) j) (fieldOnFree hCE h
        ⟨(v : CoupledCarrier ι) i, v.property i⟩) :=
    fieldOnFree_symmetric hCE h
      ⟨(u : CoupledCarrier ι) j, u.property j⟩
      ⟨(v : CoupledCarrier ι) i, v.property i⟩
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [blockField_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, starRingEnd_apply, hS.apply, hfield]
  exact Finset.sum_comm

def sourceField {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1) :
    (freeProduct (ι := ι) hCE).domain →ₗ[ℂ] CoupledCarrier ι :=
  ∑ k, blockField hCE (S k) (h k)

theorem sourceField_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1)
    (u : (freeProduct (ι := ι) hCE).domain) :
    sourceField hCE S h u = ∑ k, blockField hCE (S k) (h k) u := by
  simp only [sourceField, LinearMap.sum_apply]

theorem sourceField_symmetric {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (hS : ∀ k, (S k).IsHermitian) (h : μ → Sector 1)
    (u v : (freeProduct (ι := ι) hCE).domain) :
    inner ℂ (sourceField hCE S h u) (v : CoupledCarrier ι) =
      inner ℂ (u : CoupledCarrier ι) (sourceField hCE S h v) := by
  simp only [sourceField_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact blockField_symmetric hCE (S k) (hS k) (h k) u v

def productResolvent {CE : ℝ} (hCE : 0 ≤ CE) (r : ℝ) (hr : 0 < r) :
    CoupledCarrier ι →L[ℂ] CoupledCarrier ι :=
  liftBounded (freeResolvent hCE r hr)

@[simp] theorem productResolvent_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (x : CoupledCarrier ι) (i : ι) :
    productResolvent hCE r hr x i = freeResolvent hCE r hr (x i) :=
  liftBounded_apply _ _ _

theorem productResolvent_mem_domain {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (x : CoupledCarrier ι) :
    productResolvent hCE r hr x ∈ (freeProduct (ι := ι) hCE).domain := by
  intro i
  exact freeResolvent_mem_domain hCE r hr (x i)

theorem productResolvent_right_inverse {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (x : CoupledCarrier ι) :
    freeProduct hCE ⟨productResolvent hCE r hr x,
      productResolvent_mem_domain hCE r hr x⟩ +
      (r : ℂ) • productResolvent hCE r hr x = x := by
  apply PiLp.ext
  intro i
  change freeEnergy hCE ⟨freeResolvent hCE r hr (x i), _⟩ +
    (r : ℂ) • freeResolvent hCE r hr (x i) = x i
  rw [freeEnergy_freeResolvent, sub_add_cancel]

theorem productResolvent_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (r : ℝ) (hr : 0 < r) (x : CoupledCarrier ι) :
    ‖productResolvent hCE r hr x‖ ≤ r⁻¹ * ‖x‖ :=
  liftBounded_norm_le _ _ (inv_nonneg.mpr hr.le)
    (freeResolvent_norm_le hCE r hr) x

def sourceResolvent {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1) (r : ℝ) (hr : 0 < r) :
    CoupledCarrier ι →L[ℂ] CoupledCarrier ι :=
  ∑ k, (matrixLift (S k)).comp (liftBounded (fieldResolvent hCE (h k) r hr))

theorem sourceResolvent_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1)
    (r : ℝ) (hr : 0 < r) (x : CoupledCarrier ι) :
    sourceResolvent hCE S h r hr x =
      sourceField hCE S h ⟨productResolvent hCE r hr x,
        productResolvent_mem_domain hCE r hr x⟩ := by
  rw [sourceField_apply]
  simp only [sourceResolvent, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro k hk
  change matrixLift (S k) (liftBounded (fieldResolvent hCE (h k) r hr) x) =
    matrixLift (S k) (fieldProduct hCE (h k) _)
  exact congrArg (fun y : CoupledCarrier ι => matrixLift (S k) y) (by
    apply PiLp.ext
    intro i
    simpa only [liftBounded_apply, fieldProduct_apply, productResolvent_apply] using
      fieldResolvent_apply hCE (h k) r hr (x i))

def matrixMass (S : μ → Matrix ι ι ℂ) : ℝ := ∑ k, ‖matrixLift (S k)‖
def profileMass {CE : ℝ} (hCE : 0 ≤ CE) (h : μ → Sector 1) : ℝ :=
  ∑ k, ‖sqrtOnePhoton hCE (h k)‖
def inputMass (h : μ → Sector 1) : ℝ := ∑ k, ‖h k‖ ^ 2

theorem sourceResolvent_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1)
    (r : ℝ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    ‖sourceResolvent hCE S h r hr‖ ≤ matrixMass S *
      (2 * ε + (profileMass hCE h + inputMass h / ε) * r⁻¹) := by
  classical
  let C := 2 * ε + (profileMass hCE h + inputMass h / ε) * r⁻¹
  have hbound (k : μ) : ‖liftBounded (ι := ι) (fieldResolvent hCE (h k) r hr)‖ ≤ C := by
    have hscalar := finite_resolvent_factor_le
      (fun j : μ => ‖sqrtOnePhoton hCE (h j)‖) (fun j : μ => ‖h j‖ ^ 2)
      (fun j => norm_nonneg (sqrtOnePhoton hCE (h j)))
      (fun j => sq_nonneg ‖h j‖) r ε hr hε k
    exact (liftBounded_opNorm_le (ι := ι) (fieldResolvent hCE (h k) r hr)).trans
      ((fieldResolvent_norm_le hCE (h k) r hr ε hε).trans hscalar)
  exact finite_comp_sum_norm_le
    (fun k : μ => matrixLift (S k))
    (fun k : μ => liftBounded (ι := ι) (fieldResolvent hCE (h k) r hr)) C hbound

def hamiltonian {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1) :
    CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι :=
  perturbed (freeProduct hCE) (sourceField hCE S h)

@[simp] theorem hamiltonian_mem_domain {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1) (x : CoupledCarrier ι) :
    x ∈ (hamiltonian hCE S h).domain ↔ ∀ i, x i ∈ (freeEnergy hCE).domain := Iff.rfl

section SelfAdjointSpecialization
local instance : NormedAddCommGroup (CoupledCarrier ι) := inferInstance
local instance : InnerProductSpace ℂ (CoupledCarrier ι) := inferInstance
local instance : NormedSpace ℂ (CoupledCarrier ι) := inferInstance
local instance : CompleteSpace (CoupledCarrier ι) := inferInstance
local instance : Star (CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι) := inferInstance

theorem hamiltonian_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (hS : ∀ k, (S k).IsHermitian) (h : μ → Sector 1) :
    IsSelfAdjoint (hamiltonian hCE S h) := by
  let A : CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι := freeProduct hCE
  let V : A.domain →ₗ[ℂ] CoupledCarrier ι := sourceField hCE S h
  have ha : 0 ≤ matrixMass S := by
    unfold matrixMass
    exact Finset.sum_nonneg (fun k _ => norm_nonneg (matrixLift (S k)))
  have hd : 0 ≤ profileMass hCE h := by
    unfold profileMass
    exact Finset.sum_nonneg (fun k _ => norm_nonneg (sqrtOnePhoton hCE (h k)))
  have he : 0 ≤ inputMass h := by
    unfold inputMass
    exact Finset.sum_nonneg (fun k _ => sq_nonneg ‖h k‖)
  obtain ⟨ε, hε, r, hr, hsmall⟩ := smallness_parameters
    (matrixMass S) 0 (profileMass hCE h) (inputMass h) ha (le_refl 0) hd he
  let R : CoupledCarrier ι →L[ℂ] CoupledCarrier ι := productResolvent hCE r hr
  let T : CoupledCarrier ι →L[ℂ] CoupledCarrier ι := sourceResolvent hCE S h r hr
  have hT : ‖T‖ < 1 :=
    (sourceResolvent_norm_le hCE S h r hr ε hε).trans_lt
      (by simpa only [zero_mul, add_zero] using hsmall)
  have hDense : Dense (A.domain : Set (CoupledCarrier ι)) :=
    productOperator_denseDomain (ι := ι) (E := Carrier)
      (fun _ : ι => freeEnergy hCE) (fun _ => freeEnergy_denseDomain hCE)
  have hFree : A.IsFormalAdjoint A :=
    productOperator_isFormalAdjoint (ι := ι) (E := Carrier)
      (fun _ : ι => freeEnergy hCE) (fun _ => freeEnergy_isFormalAdjoint hCE)
  have hV : ∀ u v : A.domain,
      inner ℂ (V u) (v : CoupledCarrier ι) =
        inner ℂ (u : CoupledCarrier ι) (V v) :=
    sourceField_symmetric hCE S hS h
  have hR : ∀ x : CoupledCarrier ι, R x ∈ A.domain :=
    productResolvent_mem_domain (ι := ι) hCE r hr
  have hRight : ∀ x : CoupledCarrier ι,
      A ⟨R x, hR x⟩ + (r : ℂ) • R x = x :=
    productResolvent_right_inverse (ι := ι) hCE r hr
  have hApply : ∀ x : CoupledCarrier ι, T x = V ⟨R x, hR x⟩ :=
    sourceResolvent_apply hCE S h r hr
  have hSA : IsSelfAdjoint (perturbed A V) :=
    perturbed_isSelfAdjoint (E := CoupledCarrier ι) A V hDense hFree hV
      R hR r hRight T hApply hT
  exact hSA

end SelfAdjointSpecialization

def plusBounded {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1)
    (V : CoupledCarrier ι →L[ℂ] CoupledCarrier ι) :
    CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι :=
  boundedPerturb (hamiltonian hCE S h) V

@[simp] theorem plusBounded_mem_domain {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1)
    (V : CoupledCarrier ι →L[ℂ] CoupledCarrier ι) (x : CoupledCarrier ι) :
    x ∈ (plusBounded hCE S h V).domain ↔ ∀ i, x i ∈ (freeEnergy hCE).domain := Iff.rfl

theorem plusBounded_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (h : μ → Sector 1)
    (V : CoupledCarrier ι →L[ℂ] CoupledCarrier ι)
    (u : (plusBounded hCE S h V).domain) :
    plusBounded hCE S h V u = freeProduct hCE u +
      sourceField hCE S h u + V (u : CoupledCarrier ι) := rfl

theorem plusBounded_isSelfAdjoint {CE : ℝ} (hCE : 0 ≤ CE)
    (S : μ → Matrix ι ι ℂ) (hS : ∀ k, (S k).IsHermitian) (h : μ → Sector 1)
    (V : CoupledCarrier ι →L[ℂ] CoupledCarrier ι)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y)) :
    IsSelfAdjoint (plusBounded hCE S h V) :=
  boundedPerturb_isSelfAdjoint _ (hamiltonian_isSelfAdjoint hCE S hS h) V hV

end ActualPhoton
end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteWeightedHamiltonian
