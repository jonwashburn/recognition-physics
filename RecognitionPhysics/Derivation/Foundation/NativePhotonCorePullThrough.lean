import RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveRealResolvent
import RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCoreAdjoint
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCorePullThrough

open Filter LinearPMap NativePhotonGraphCoreAdjoint
open NativePhotonPositiveRealResolvent
open scoped Topology InnerProductSpace

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def coreDomain (S : E →ₗ.[ℂ] E) (C : Submodule ℂ E)
    (hC : C ≤ S.domain) (x : C) : S.domain := ⟨x, hC x.property⟩

def restrictCore (S : E →ₗ.[ℂ] E) (C : Submodule ℂ E)
    (hC : C ≤ S.domain)
    (hInv : ∀ x : C, S (coreDomain S C hC x) ∈ C) : C →ₗ[ℂ] C where
  toFun x := ⟨S (coreDomain S C hC x), hInv x⟩
  map_add' x y := by
    apply Subtype.ext
    exact S.toFun.map_add (coreDomain S C hC x) (coreDomain S C hC y)
  map_smul' c x := by
    apply Subtype.ext
    exact S.toFun.map_smul c (coreDomain S C hC x)

@[simp] theorem restrictCore_coe (S : E →ₗ.[ℂ] E) (C : Submodule ℂ E)
    (hC : C ≤ S.domain)
    (hInv : ∀ x : C, S (coreDomain S C hC x) ∈ C) (x : C) :
    (restrictCore S C hC hInv x : E) = S (coreDomain S C hC x) := rfl

theorem pairing_from_formalAdjoint
    (A B : E →ₗ.[ℂ] E) (hAB : A.IsFormalAdjoint B)
    (C : Submodule ℂ E) (hC : C ≤ A.domain) (R : C →ₗ[ℂ] C)
    (hR : ∀ x : C, A (coreDomain A C hC x) = (R x : E))
    (psi : B.domain) :
    ∀ x : C, inner ℂ (R x : E) (psi : E) = inner ℂ (x : E) (B psi) := by
  intro x
  rw [← hR]
  exact hAB (coreDomain A C hC x) psi

theorem core_commutator_test
    (S : E →ₗ.[ℂ] E) (hS : IsSelfAdjoint S)
    (C : Submodule ℂ E) (hC : C ≤ S.domain)
    (S0 R : C →ₗ[ℂ] C)
    (hS0 : ∀ x : C, S (coreDomain S C hC x) = (S0 x : E))
    (Q : E →L[ℂ] E)
    (hQ : ∀ x y : E, inner ℂ (Q x) y = inner ℂ x (Q y))
    (lambda : ℝ) (gamma : ℂ)
    (hComm : ∀ x : C,
      (R (S0 x) : E) + (lambda : ℂ) • (R x : E) =
        (S0 (R x) : E) - star gamma • Q (x : E))
    (psi : S.domain) (hGround : S psi = 0) (y : E)
    (hPair : ∀ x : C,
      inner ℂ (R x : E) (psi : E) = inner ℂ (x : E) y) :
    ∀ x : C,
      inner ℂ (S (coreDomain S C hC x) + (lambda : ℂ) • (x : E)) y =
        inner ℂ (x : E) ((-gamma) • Q (psi : E)) := by
  have hSym : S.IsFormalAdjoint S := by
    simpa only [LinearPMap.isSelfAdjoint_def.mp hS] using
      LinearPMap.adjoint_isFormalAdjoint hS.dense_domain
  intro x
  have hZero : inner ℂ (S0 (R x) : E) (psi : E) = 0 := by
    calc
      _ = inner ℂ (S (coreDomain S C hC (R x))) (psi : E) := by rw [hS0]
      _ = inner ℂ (R x : E) (S psi) := hSym _ _
      _ = 0 := by rw [hGround, inner_zero_right]
  rw [hS0]
  calc
    inner ℂ ((S0 x : E) + (lambda : ℂ) • (x : E)) y =
        inner ℂ (R (S0 x + (lambda : ℂ) • x) : E) (psi : E) :=
      (hPair (S0 x + (lambda : ℂ) • x)).symm
    _ = inner ℂ ((S0 (R x) : E) - star gamma • Q (x : E)) (psi : E) := by
      congr 1
      calc
        (R (S0 x + (lambda : ℂ) • x) : E) =
            (R (S0 x) : E) + (lambda : ℂ) • (R x : E) := by
          simp only [_root_.map_add, _root_.map_smul,
            Submodule.coe_add, Submodule.coe_smul]
        _ = _ := hComm x
    _ = inner ℂ (x : E) ((-gamma) • Q (psi : E)) := by
      simp only [inner_sub_left, inner_smul_left, starRingEnd_apply,
        star_star, hZero, hQ, inner_smul_right, zero_sub, neg_mul]

theorem pullthrough_domain_of_core_commutator
    (S : E →ₗ.[ℂ] E) (hS : IsSelfAdjoint S)
    (C : Submodule ℂ E) (hC : C ≤ S.domain)
    (S0 R : C →ₗ[ℂ] C)
    (hS0 : ∀ x : C, S (coreDomain S C hC x) = (S0 x : E))
    (Q : E →L[ℂ] E)
    (hQ : ∀ x y : E, inner ℂ (Q x) y = inner ℂ x (Q y))
    (lambda : ℝ) (gamma : ℂ)
    (hComm : ∀ x : C,
      (R (S0 x) : E) + (lambda : ℂ) • (R x : E) =
        (S0 (R x) : E) - star gamma • Q (x : E))
    (approx : S.domain → ℕ → S.domain)
    (hCore : ∀ x n, (approx x n : E) ∈ C)
    (hApprox : ∀ x, Tendsto (fun n => (approx x n : E)) atTop (𝓝 (x : E)))
    (hImage : ∀ x, Tendsto (fun n => S (approx x n)) atTop (𝓝 (S x)))
    (psi : S.domain) (hGround : S psi = 0) (y : E)
    (hPair : ∀ x : C,
      inner ℂ (R x : E) (psi : E) = inner ℂ (x : E) y) :
    ∃ hy : y ∈ S.domain,
      S ⟨y, hy⟩ + (lambda : ℂ) • y = (-gamma) • Q (psi : E) := by
  apply selfAdjoint_shifted_value_of_core_approximations
    S hS C approx hCore hApprox hImage lambda y ((-gamma) • Q (psi : E))
  intro x hx
  have ht := core_commutator_test S hS C hC S0 R hS0 Q hQ
    lambda gamma hComm psi hGround y hPair (⟨(x : E), hx⟩ : C)
  simpa only [coreDomain] using ht

theorem solution_eq_resolvent
    (S : E →ₗ.[ℂ] E) (hS : IsSelfAdjoint S)
    (hpos : ∀ x : S.domain, 0 ≤ (inner ℂ (x : E) (S x)).re)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (y w : E) (hy : y ∈ S.domain)
    (hEq : S ⟨y, hy⟩ + (lambda : ℂ) • y = w) :
    y = resolvent S hS hpos lambda hlambda w := by
  calc
    y = resolvent S hS hpos lambda hlambda
        (S ⟨y, hy⟩ + (lambda : ℂ) • y) :=
      (resolvent_shift_apply S hS hpos lambda hlambda ⟨y, hy⟩).symm
    _ = _ := congrArg (resolvent S hS hpos lambda hlambda) hEq

theorem solution_eq_normalizedResolvent
    (S : E →ₗ.[ℂ] E) (hS : IsSelfAdjoint S)
    (hpos : ∀ x : S.domain, 0 ≤ (inner ℂ (x : E) (S x)).re)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (z : ℂ) (y b : E) (hy : y ∈ S.domain)
    (hEq : S ⟨y, hy⟩ + (lambda : ℂ) • y =
      (-((lambda : ℂ) * z)) • b) :
    y = (-z) • normalizedResolvent S hS hpos lambda hlambda b := by
  rw [solution_eq_resolvent S hS hpos lambda hlambda y
    ((-((lambda : ℂ) * z)) • b) hy hEq]
  rw [_root_.map_smul, normalizedResolvent_apply, smul_smul]
  congr 1
  ring

theorem solution_norm_le
    (S : E →ₗ.[ℂ] E) (hS : IsSelfAdjoint S)
    (hpos : ∀ x : S.domain, 0 ≤ (inner ℂ (x : E) (S x)).re)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (z : ℂ) (y b : E) (hy : y ∈ S.domain)
    (hEq : S ⟨y, hy⟩ + (lambda : ℂ) • y =
      (-((lambda : ℂ) * z)) • b) :
    ‖y‖ ≤ ‖z‖ * ‖b‖ := by
  rw [solution_eq_normalizedResolvent S hS hpos lambda hlambda z y b hy hEq,
    norm_smul, norm_neg]
  exact mul_le_mul_of_nonneg_left
    (normalizedResolvent_norm_bound S hS hpos lambda hlambda b) (norm_nonneg z)

theorem zero_source_solution_eq_zero
    (S : E →ₗ.[ℂ] E) (hS : IsSelfAdjoint S)
    (hpos : ∀ x : S.domain, 0 ≤ (inner ℂ (x : E) (S x)).re)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (y : E) (hy : y ∈ S.domain)
    (hEq : S ⟨y, hy⟩ + (lambda : ℂ) • y = 0) : y = 0 := by
  rw [solution_eq_resolvent S hS hpos lambda hlambda y 0 hy hEq, _root_.map_zero]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCorePullThrough
