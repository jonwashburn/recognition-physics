import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryLift

open Matrix
open scoped BigOperators InnerProductSpace
noncomputable section

variable {ι κ ν H : Type*}
variable [finiteI : Fintype ι] [Fintype κ] [Fintype ν]
variable [decidableI : DecidableEq ι] [decidableK : DecidableEq κ] [DecidableEq ν]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Product (ι H : Type*) := PiLp 2 (fun _ : ι => H)

def lift (U : Matrix ι κ ℂ) : Product κ H →L[ℂ] Product ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i =>
      ∑ j, U i j • PiLp.proj (𝕜 := ℂ) 2 (fun _ : κ => H) j)

omit decidableI decidableK in
@[simp] theorem lift_apply (U : Matrix ι κ ℂ) (x : Product κ H) (i : ι) :
    lift U x i = ∑ j, U i j • x j := by
  simp [lift, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

omit decidableI decidableK [DecidableEq ν] in
theorem lift_mul_apply (U : Matrix ι κ ℂ) (V : Matrix κ ν ℂ)
    (x : Product ν H) : lift U (lift V x) = lift (U * V) x := by
  apply PiLp.ext
  intro i
  simp only [lift_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    SemigroupAction.mul_smul]
  exact Finset.sum_comm

@[simp] theorem lift_one_apply (x : Product ι H) :
    lift (1 : Matrix ι ι ℂ) x = x := by
  apply PiLp.ext
  intro i
  simp [lift_apply, Matrix.one_apply]

omit decidableI decidableK in

theorem lift_inner (U : Matrix ι κ ℂ) (x : Product κ H) (y : Product ι H) :
    inner ℂ (lift U x) y = inner ℂ x (lift Uᴴ y) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [lift_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Matrix.conjTranspose_apply, starRingEnd_apply]
  exact Finset.sum_comm

omit decidableI in
theorem lift_inner_self (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1)
    (x : Product κ H) : inner ℂ (lift U x) (lift U x) = inner ℂ x x := by
  rw [lift_inner, lift_mul_apply, hU, lift_one_apply]

omit decidableI in
theorem lift_norm (U : Matrix ι κ ℂ) (hU : Uᴴ * U = 1)
    (x : Product κ H) : ‖lift U x‖ = ‖x‖ := by
  have hs : ‖lift U x‖ ^ 2 = ‖x‖ ^ 2 := by
    calc
      ‖lift U x‖ ^ 2 = (inner ℂ (lift U x) (lift U x)).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (lift U x)).symm
      _ = (inner ℂ x x).re := congrArg Complex.re (lift_inner_self U hU x)
      _ = ‖x‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x
  nlinarith [norm_nonneg (lift U x), norm_nonneg x]

def unitaryLift (U : Matrix ι κ ℂ) (hcols : Uᴴ * U = 1) (hrows : U * Uᴴ = 1) :
    Product κ H ≃ₗᵢ[ℂ] Product ι H where
  toLinearEquiv :=
    { toLinearMap := (lift U).toLinearMap
      invFun := lift Uᴴ
      left_inv := by
        intro x
        change lift Uᴴ (lift U x) = x
        rw [lift_mul_apply, hcols, lift_one_apply]
      right_inv := by
        intro x
        change lift U (lift Uᴴ x) = x
        rw [lift_mul_apply, hrows, lift_one_apply] }
  norm_map' := lift_norm U hcols

@[simp] theorem unitaryLift_apply (U : Matrix ι κ ℂ)
    (hcols : Uᴴ * U = 1) (hrows : U * Uᴴ = 1) (x : Product κ H) :
    unitaryLift U hcols hrows x = lift U x := rfl

@[simp] theorem unitaryLift_symm_apply (U : Matrix ι κ ℂ)
    (hcols : Uᴴ * U = 1) (hrows : U * Uᴴ = 1) (x : Product ι H) :
    (unitaryLift U hcols hrows).symm x = lift Uᴴ x := rfl

omit decidableI decidableK in

theorem lift_mem_components (D : Submodule ℂ H) (U : Matrix ι κ ℂ)
    (x : Product κ H) (hx : ∀ j, x j ∈ D) : ∀ i, lift U x i ∈ D := by
  intro i
  rw [lift_apply]
  exact D.sum_mem fun j _ => D.smul_mem (U i j) (hx j)

theorem unitaryLift_mem_components_iff (D : Submodule ℂ H) (U : Matrix ι κ ℂ)
    (hcols : Uᴴ * U = 1) (hrows : U * Uᴴ = 1) (x : Product κ H) :
    (∀ i, unitaryLift U hcols hrows x i ∈ D) ↔ ∀ j, x j ∈ D := by
  constructor
  · intro hx
    have h := lift_mem_components D Uᴴ (lift U x) hx
    simpa only [lift_mul_apply, hcols, lift_one_apply] using h
  · exact lift_mem_components D U x

def componentValue (D : Submodule ℂ H) (f : D →ₗ[ℂ] H)
    (x : Product ι H) (hx : ∀ i, x i ∈ D) : Product ι H :=
  WithLp.toLp 2 (fun i => f ⟨x i, hx i⟩)

omit finiteI decidableI in
@[simp] theorem componentValue_apply (D : Submodule ℂ H) (f : D →ₗ[ℂ] H)
    (x : Product ι H) (hx : ∀ i, x i ∈ D) (i : ι) :
    componentValue D f x hx i = f ⟨x i, hx i⟩ := rfl

omit decidableI decidableK in

theorem componentValue_lift (D : Submodule ℂ H) (f : D →ₗ[ℂ] H)
    (U : Matrix ι κ ℂ) (x : Product κ H) (hx : ∀ j, x j ∈ D) :
    componentValue D f (lift U x) (lift_mem_components D U x hx) =
      lift U (componentValue D f x hx) := by
  apply PiLp.ext
  intro i
  rw [componentValue_apply]
  conv_rhs => rw [lift_apply]
  have he : (⟨lift U x i, lift_mem_components D U x hx i⟩ : D) =
      ∑ j, U i j • (⟨x j, hx j⟩ : D) := by
    apply Subtype.ext
    simp [lift_apply]
  rw [he, _root_.map_sum]
  simp only [_root_.map_smul, componentValue_apply]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonUnitaryLift
