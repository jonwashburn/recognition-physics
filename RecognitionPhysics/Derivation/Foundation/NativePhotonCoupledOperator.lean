import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledEnergy
import RecognitionPhysics.Derivation.Foundation.NativePhotonNeumannPerturbation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.NhdsWithin

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

open NativePhotonCoupledEnergy

open LinearPMap
open NativePhotonPhysicalField NativePhotonSourceHamiltonian
open NativePhotonNeumannPerturbation
open scoped BigOperators InnerProductSpace ENNReal ComplexOrder

noncomputable section

section BoundedPerturbation

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem selfAdjoint_formal (A : E →ₗ.[ℂ] E)
    (hA : IsSelfAdjoint A) : A.IsFormalAdjoint A := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  simpa only [LinearPMap.isSelfAdjoint_def.mp hA] using h

def boundedPerturb (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) :
    E →ₗ.[ℂ] E :=
  perturbed A (V.toLinearMap.comp A.domain.subtype)

@[simp] theorem boundedPerturb_domain
    (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) :
    (boundedPerturb A V).domain = A.domain := rfl

theorem boundedPerturb_apply
    (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) (u : A.domain) :
    boundedPerturb A V u = A u + V (u : E) := rfl

theorem boundedPerturb_isSelfAdjoint
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E)
    (hV : ∀ x y : E, inner ℂ (V x) y = inner ℂ x (V y)) :
    IsSelfAdjoint (boundedPerturb A V) := by
  let T := boundedPerturb A V
  have hTdense : Dense (T.domain : Set E) := hA.dense_domain
  have hTsym : T.IsFormalAdjoint T :=
    perturbed_isFormalAdjoint A
      (V.toLinearMap.comp A.domain.subtype)
      (selfAdjoint_formal A hA)
      (fun u v => hV (u : E) (v : E))
  let S : E →ₗ.[ℂ] E :=
    perturbed T† (-(V.toLinearMap.comp T†.domain.subtype))
  have hSA : S.IsFormalAdjoint A := by
    intro u v
    have ht := LinearPMap.adjoint_isFormalAdjoint hTdense u v
    change inner ℂ (T† u) (v : E) =
      inner ℂ (u : E) (A v + V (v : E)) at ht
    rw [inner_add_right] at ht
    change inner ℂ (T† u + -V (u : E)) (v : E) =
      inner ℂ (u : E) (A v)
    rw [inner_add_left, inner_neg_left, hV, ht]
    abel
  have hSle : S ≤ A := by
    have h := hSA.symm.le_adjoint hA.dense_domain
    simpa only [LinearPMap.isSelfAdjoint_def.mp hA] using h
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · refine ⟨hSle.1, ?_⟩
    intro u v huv
    have h : T† u + -V (u : E) = A v := hSle.2 huv
    change T† u = A v + V (v : E)
    have hv : V (u : E) = V (v : E) := congrArg V huv
    rw [hv] at h
    calc
      T† u = (T† u + -V (v : E)) + V (v : E) := by abel
      _ = A v + V (v : E) := by rw [h]
  · exact hTsym.le_adjoint hTdense

end BoundedPerturbation

section FiniteProduct

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

abbrev HilbertProduct (ι E : Type*) := PiLp 2 (fun _ : ι => E)

def productDomain (A : ι → E →ₗ.[ℂ] E) :
    Submodule ℂ (HilbertProduct ι E) where
  carrier := {x | ∀ i, x i ∈ (A i).domain}
  zero_mem' := by
    intro i
    exact (A i).domain.zero_mem
  add_mem' := by
    intro x y hx hy i
    exact (A i).domain.add_mem (hx i) (hy i)
  smul_mem' := by
    intro c x hx i
    exact (A i).domain.smul_mem c (hx i)

@[simp] theorem mem_productDomain
    (A : ι → E →ₗ.[ℂ] E) (x : HilbertProduct ι E) :
    x ∈ productDomain A ↔ ∀ i, x i ∈ (A i).domain := Iff.rfl

def productLinear (A : ι → E →ₗ.[ℂ] E) :
    productDomain A →ₗ[ℂ] HilbertProduct ι E where
  toFun x := WithLp.toLp 2
    (fun i => A i ⟨(x : HilbertProduct ι E) i, x.property i⟩)
  map_add' := by
    intro x y
    apply PiLp.ext
    intro i
    change A i
        (⟨(x : HilbertProduct ι E) i, x.property i⟩ +
          ⟨(y : HilbertProduct ι E) i, y.property i⟩) =
      A i ⟨(x : HilbertProduct ι E) i, x.property i⟩ +
        A i ⟨(y : HilbertProduct ι E) i, y.property i⟩
    exact (A i).map_add _ _
  map_smul' := by
    intro c x
    apply PiLp.ext
    intro i
    change A i
        (c • ⟨(x : HilbertProduct ι E) i, x.property i⟩) =
      c • A i ⟨(x : HilbertProduct ι E) i, x.property i⟩
    exact (A i).map_smul _ _

def productOperator (A : ι → E →ₗ.[ℂ] E) :
    HilbertProduct ι E →ₗ.[ℂ] HilbertProduct ι E :=
  ⟨productDomain A, productLinear A⟩

@[simp] theorem productOperator_apply
    (A : ι → E →ₗ.[ℂ] E)
    (x : (productOperator A).domain) (i : ι) :
    productOperator A x i =
      A i ⟨(x : HilbertProduct ι E) i, x.property i⟩ := rfl

theorem productOperator_denseDomain
    (A : ι → E →ₗ.[ℂ] E)
    (hDense : ∀ i, Dense ((A i).domain : Set E)) :
    Dense ((productOperator A).domain : Set (HilbertProduct ι E)) := by
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)
  have hd : Dense (Set.pi Set.univ (fun i => ((A i).domain : Set E))) :=
    dense_pi Set.univ (fun i _ => hDense i)
  have hi := e.symm.surjective.denseRange.dense_image e.symm.continuous hd
  apply hi.mono
  rintro x ⟨y, hy, rfl⟩
  change ∀ i, y i ∈ (A i).domain
  intro i
  exact hy i (Set.mem_univ i)

def productSingle (A : ι → E →ₗ.[ℂ] E) (i : ι)
    (v : (A i).domain) : (productOperator A).domain :=
  ⟨WithLp.toLp 2 (Pi.single i (v : E)), by
    intro j
    by_cases h : j = i
    · subst j
      simpa using v.property
    · simpa [Pi.single_eq_of_ne h] using (A j).domain.zero_mem⟩

theorem productOperator_single (A : ι → E →ₗ.[ℂ] E)
    (i : ι) (v : (A i).domain) :
    productOperator A (productSingle A i v) =
      WithLp.toLp 2 (Pi.single i (A i v)) := by
  apply PiLp.ext
  intro j
  by_cases h : j = i
  · subst j
    simp [productOperator_apply, productSingle]
  · simp [productOperator_apply, productSingle, h]
    change (A j).toFun 0 = 0
    exact _root_.map_zero _

theorem product_inner_single_right
    (x : HilbertProduct ι E) (i : ι) (v : E) :
    inner ℂ x (WithLp.toLp 2 (Pi.single i v)) =
      inner ℂ (x i) v := by
  simp [PiLp.inner_apply, Pi.single_apply, apply_ite]

theorem productOperator_isFormalAdjoint
    (A : ι → E →ₗ.[ℂ] E)
    (hA : ∀ i, (A i).IsFormalAdjoint (A i)) :
    (productOperator A).IsFormalAdjoint (productOperator A) := by
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact hA i
    ⟨(x : HilbertProduct ι E) i, x.property i⟩
    ⟨(y : HilbertProduct ι E) i, y.property i⟩

theorem productOperator_adjoint_mem_and_apply
    (A : ι → E →ₗ.[ℂ] E)
    (hA : ∀ i, IsSelfAdjoint (A i))
    (u : (productOperator A)†.domain) :
    ∃ hu : (u : HilbertProduct ι E) ∈ (productOperator A).domain,
      (productOperator A)† u =
        productOperator A ⟨(u : HilbertProduct ι E), hu⟩ := by
  classical
  have hd := productOperator_denseDomain A (fun i => (hA i).dense_domain)
  have hc : ∀ i, ∃ hi : (u : HilbertProduct ι E) i ∈ (A i).domain,
      (productOperator A)† u i =
        A i ⟨(u : HilbertProduct ι E) i, hi⟩ := by
    intro i
    have hp (v : (A i).domain) :
        inner ℂ ((productOperator A)† u i) (v : E) =
          inner ℂ ((u : HilbertProduct ι E) i) (A i v) := by
      have ht := LinearPMap.adjoint_isFormalAdjoint hd u
        (productSingle A i v)
      change inner ℂ ((productOperator A)† u)
          (WithLp.toLp 2 (Pi.single i (v : E))) =
        inner ℂ (u : HilbertProduct ι E)
          (productOperator A (productSingle A i v)) at ht
      rw [productOperator_single, product_inner_single_right,
        product_inner_single_right] at ht
      exact ht
    have hm : (u : HilbertProduct ι E) i ∈ (A i)†.domain :=
      LinearPMap.mem_adjoint_domain_of_exists
        ((u : HilbertProduct ι E) i)
        ⟨(productOperator A)† u i, hp⟩
    have he := LinearPMap.adjoint_apply_eq (hA i).dense_domain
      ⟨(u : HilbertProduct ι E) i, hm⟩ hp
    have ha : (A i)† = A i := LinearPMap.isSelfAdjoint_def.mp (hA i)
    have hi : (u : HilbertProduct ι E) i ∈ (A i).domain := by
      simpa only [ha] using hm
    refine ⟨hi, ?_⟩
    have hmap : (A i)† ⟨(u : HilbertProduct ι E) i, hm⟩ =
        A i ⟨(u : HilbertProduct ι E) i, hi⟩ :=
      (le_of_eq ha : (A i)† ≤ A i).2 rfl
    exact he.symm.trans hmap
  choose hm he using hc
  refine ⟨hm, ?_⟩
  apply PiLp.ext
  intro i
  exact he i

theorem productOperator_isSelfAdjoint
    (A : ι → E →ₗ.[ℂ] E)
    (hA : ∀ i, IsSelfAdjoint (A i)) :
    IsSelfAdjoint (productOperator A) := by
  have hd := productOperator_denseDomain A (fun i => (hA i).dense_domain)
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hm, _⟩ :=
        productOperator_adjoint_mem_and_apply A hA ⟨x, hx⟩
      exact hm
    · intro u v huv
      obtain ⟨hm, he⟩ := productOperator_adjoint_mem_and_apply A hA u
      have hv :
          (⟨(u : HilbertProduct ι E), hm⟩ :
            (productOperator A).domain) = v :=
        Subtype.ext huv
      rw [hv] at he
      exact he
  · exact (productOperator_isFormalAdjoint A
      (fun i => selfAdjoint_formal (A i) (hA i))).le_adjoint hd

end FiniteProduct

section Coupled

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local instance : NormedSpace ℂ Carrier := inferInstance

abbrev CoupledCarrier (ι : Type*) :=
  PiLp 2 (fun _ : ι => Carrier)

local instance : NormedSpace ℂ (CoupledCarrier ι) := inferInstance
local instance : NormedSpace ℂ (ι → Carrier) := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : SMul ℂ (CoupledCarrier ι →L[ℂ] Carrier) := inferInstance

set_option maxHeartbeats 2000000 in

def matrixLift (K : Matrix ι ι ℂ) :
    CoupledCarrier ι →L[ℂ] CoupledCarrier ι :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => Carrier)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j, K i j • PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι => Carrier) j)

@[simp] theorem matrixLift_apply (K : Matrix ι ι ℂ)
    (x : CoupledCarrier ι) (i : ι) :
    matrixLift K x i = ∑ j, K i j • x j := by
  simp [matrixLift, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply]

theorem matrixLift_norm_le (K : Matrix ι ι ℂ) (x : CoupledCarrier ι) :
    ‖matrixLift K x‖ ≤ ‖matrixLift K‖ * ‖x‖ :=
  (matrixLift K).le_opNorm x

theorem matrixLift_symmetric (K : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (x y : CoupledCarrier ι) :
    inner ℂ (matrixLift K x) y = inner ℂ x (matrixLift K y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [matrixLift_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, starRingEnd_apply, hK.apply]
  exact Finset.sum_comm

theorem matrixLift_isSelfAdjoint (K : Matrix ι ι ℂ)
    (hK : K.IsHermitian) : IsSelfAdjoint (matrixLift K) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (matrixLift_symmetric K hK)

def componentOperator {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q ℓ : ℝ) : Carrier →ₗ.[ℂ] Carrier :=
  boundedPerturb (hamiltonian hCE z q)
    ((ℓ : ℂ) • ContinuousLinearMap.id ℂ Carrier)

theorem componentOperator_apply {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q ℓ : ℝ) (u : (freeEnergy hCE).domain) :
    componentOperator hCE z q ℓ u =
      hamiltonian hCE z q u + (ℓ : ℂ) • (u : Carrier) := rfl

theorem componentOperator_isSelfAdjoint {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (q ℓ : ℝ) :
    IsSelfAdjoint (componentOperator hCE z q ℓ) := by
  apply boundedPerturb_isSelfAdjoint
    (hamiltonian hCE z q) (hamiltonian_isSelfAdjoint hCE z q)
  intro x y
  change inner ℂ ((ℓ : ℂ) • x) y =
    inner ℂ x ((ℓ : ℂ) • y)
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

def diagonalOperator {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q ℓ : ι → ℝ) :
    CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι :=
  productOperator (fun i => componentOperator hCE z (q i) (ℓ i))

theorem diagonalOperator_isSelfAdjoint {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (q ℓ : ι → ℝ) :
    IsSelfAdjoint (diagonalOperator hCE z q ℓ) :=
  productOperator_isSelfAdjoint _
    (fun i => componentOperator_isSelfAdjoint hCE z (q i) (ℓ i))

def coupledOperator {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (K : Matrix ι ι ℂ) (q ℓ : ι → ℝ) :
    CoupledCarrier ι →ₗ.[ℂ] CoupledCarrier ι :=
  boundedPerturb (diagonalOperator hCE z q ℓ) (matrixLift K)

@[simp] theorem coupledOperator_mem_domain {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q ℓ : ι → ℝ) (x : CoupledCarrier ι) :
    x ∈ (coupledOperator hCE z K q ℓ).domain ↔
      ∀ i, x i ∈ (freeEnergy hCE).domain := Iff.rfl

theorem coupledOperator_isSelfAdjoint {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (q ℓ : ι → ℝ) :
    IsSelfAdjoint (coupledOperator hCE z K q ℓ) :=
  boundedPerturb_isSelfAdjoint
    (diagonalOperator hCE z q ℓ)
    (diagonalOperator_isSelfAdjoint hCE z q ℓ)
    (matrixLift K) (matrixLift_symmetric K hK)

theorem coupledOperator_denseDomain {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q ℓ : ι → ℝ) :
    Dense ((coupledOperator hCE z K q ℓ).domain :
      Set (CoupledCarrier ι)) :=
  (diagonalOperator_isSelfAdjoint hCE z q ℓ).dense_domain

theorem coupledOperator_isClosed {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (q ℓ : ι → ℝ) :
    (coupledOperator hCE z K q ℓ).IsClosed :=
  (coupledOperator_isSelfAdjoint hCE z K hK q ℓ).isClosed

theorem coupledOperator_isFormalAdjoint {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (hK : K.IsHermitian) (q ℓ : ι → ℝ) :
    (coupledOperator hCE z K q ℓ).IsFormalAdjoint
      (coupledOperator hCE z K q ℓ) :=
  selfAdjoint_formal _
    (coupledOperator_isSelfAdjoint hCE z K hK q ℓ)

theorem coupledOperator_apply {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q ℓ : ι → ℝ)
    (u : (coupledOperator hCE z K q ℓ).domain) (i : ι) :
    coupledOperator hCE z K q ℓ u i =
      (∑ j, K i j • (u : CoupledCarrier ι) j) +
      hamiltonian hCE z (q i)
        ⟨(u : CoupledCarrier ι) i, u.property i⟩ +
      (ℓ i : ℂ) • (u : CoupledCarrier ι) i := by
  change
    (hamiltonian hCE z (q i)
        ⟨(u : CoupledCarrier ι) i, u.property i⟩ +
      (ℓ i : ℂ) • (u : CoupledCarrier ι) i) +
      matrixLift K (u : CoupledCarrier ι) i = _
  rw [matrixLift_apply]
  abel

def coupledDomainVector {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (K : Matrix ι ι ℂ) (q ℓ : ι → ℝ)
    (ψ : Domain (ι := ι) hCE) :
    (coupledOperator hCE z K q ℓ).domain :=
  ⟨WithLp.toLp 2 (fun i => (ψ i : Carrier)), fun i => (ψ i).property⟩

theorem coupledOperator_eq_value {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q ℓ : ι → ℝ) (ψ : Domain (ι := ι) hCE) :
    coupledOperator hCE z K q ℓ
        (coupledDomainVector hCE z K q ℓ ψ) =
      WithLp.toLp 2 (value hCE z K q ℓ ψ) := by
  apply PiLp.ext
  intro i
  rw [coupledOperator_apply]
  rfl

set_option maxHeartbeats 1000000 in
theorem coupledOperator_expectation {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q ℓ : ι → ℝ)
    (u : (coupledOperator hCE z K q ℓ).domain) :
    (inner ℂ (u : CoupledCarrier ι)
      (coupledOperator hCE z K q ℓ u)).re =
    expectation hCE z K q ℓ
      (fun i => ⟨(u : CoupledCarrier ι) i, u.property i⟩) := by
  rw [PiLp.inner_apply]
  unfold expectation
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [coupledOperator_apply]
  rfl

theorem coupledOperator_lower_bound {CE : ℝ}
    (hCE : 0 ≤ CE) (z : Sector 1) (K : Matrix ι ι ℂ)
    (q ℓ : ι → ℝ) (E : ℝ)
    (hK : (K - (E : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef)
    (hℓ : ∀ i, 0 ≤ ℓ i)
    (u : (coupledOperator hCE z K q ℓ).domain) :
    E * ‖(u : CoupledCarrier ι)‖ ^ 2 ≤
      (inner ℂ (u : CoupledCarrier ι)
        (coupledOperator hCE z K q ℓ u)).re := by
  rw [coupledOperator_expectation, PiLp.norm_sq_eq_of_L2]
  exact expectation_lower_bound hCE z K q ℓ E hK hℓ
    (fun i => ⟨(u : CoupledCarrier ι) i, u.property i⟩)

end Coupled

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
