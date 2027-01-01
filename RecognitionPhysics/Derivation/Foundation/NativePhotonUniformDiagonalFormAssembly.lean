import RecognitionPhysics.Derivation.Foundation.NativePhotonDirectSumLowerBound
import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyFormBounds

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonUniformDiagonalFormAssembly

open NativePhotonPhysicalField NativePhotonCoupledOperator
open NativePhotonRawFamilyFormBounds
open scoped InnerProductSpace BigOperators
set_option autoImplicit false

section RawSupplier
variable {ι σ κ : Type*} [Fintype κ] {CE : ℝ} (hCE : 0 ≤ CE)
  (h : ι → σ → κ → Sector 1) (ell : ι → σ → κ → ℝ)

def UniformRawBudgetSupplier (g : ℝ) : Prop :=
  ∃ eta K : ℝ, 0 < eta ∧ 0 ≤ 1 + g * eta ∧
    ∀ r j, RawUpperFormBudget hCE (h r j) (ell r j) eta K

theorem common_raw_baseline (g : ℝ)
    (hsupplier : g < 0 → UniformRawBudgetSupplier hCE h ell g) :
    ∃ c : ℝ, ∀ r j (u : (freeEnergy hCE).domain),
      c * ‖(u : Carrier)‖ ^ 2 ≤
        (inner ℂ (u : Carrier)
          (NativePhotonRawFamilyHamiltonian.hamiltonian hCE
            (fun _ : κ => g) (h r j) (ell r j) u)).re := by
  by_cases hg : 0 ≤ g
  · refine ⟨0, ?_⟩
    intro r j u
    simpa only [zero_mul] using hamiltonian_nonnegative hCE
      (fun _ : κ => g) (h r j) (ell r j) (fun _ => hg) u
  · have hneg : g < 0 := lt_of_not_ge hg
    obtain ⟨eta, K, _heta, hfree, hbudget⟩ := hsupplier hneg
    exact ⟨g * K, fun r j u =>
      hamiltonian_lower_bound_of_raw_upper_form hCE (h r j) (ell r j)
        g eta K hneg.le hfree (hbudget r j) u⟩
end RawSupplier

section GenericAssembly
variable {ι σ E : Type*} [Fintype σ] [DecidableEq σ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem product_lower_bound (A : σ → E →ₗ.[ℂ] E) (c : ℝ)
    (hA : ∀ j (u : (A j).domain), c * ‖(u : E)‖ ^ 2 ≤
      (inner ℂ (u : E) (A j u)).re)
    (u : (productOperator A).domain) :
    c * ‖(u : HilbertProduct σ E)‖ ^ 2 ≤
      (inner ℂ (u : HilbertProduct σ E) (productOperator A u)).re := by
  have hn : ‖(u : HilbertProduct σ E)‖ ^ 2 =
      ∑ j, ‖(u : HilbertProduct σ E) j‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), PiLp.inner_apply, map_sum]
    simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [hn, Finset.mul_sum, PiLp.inner_apply, Complex.re_sum]
  exact Finset.sum_le_sum fun j _ => hA j
    ⟨(u : HilbertProduct σ E) j, u.property j⟩

theorem bounded_positive_lower_bound
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : F →ₗ.[ℂ] F) (electric holding : F →L[ℂ] F) (c : ℝ)
    (hA : ∀ u : A.domain, c * ‖(u : F)‖ ^ 2 ≤
      (inner ℂ (u : F) (A u)).re)
    (helectric : ∀ u : F, 0 ≤ (inner ℂ u (electric u)).re)
    (hholding : ∀ u : F, 0 ≤ (inner ℂ u (holding u)).re)
    (u : (boundedPerturb A (electric + holding)).domain) :
    c * ‖(u : F)‖ ^ 2 ≤
      (inner ℂ (u : F) (boundedPerturb A (electric + holding) u)).re := by
  change c * ‖(u : F)‖ ^ 2 ≤
    (inner ℂ (u : F) (A u + (electric (u : F) + holding (u : F)))).re
  rw [inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
  linarith [hA u, helectric (u : F), hholding (u : F)]

theorem diagonal_lower_bound
    (A : ι → σ → E →ₗ.[ℂ] E)
    (electric holding : ι → HilbertProduct σ E →L[ℂ] HilbertProduct σ E)
    (c : ℝ)
    (hA : ∀ r j (u : (A r j).domain), c * ‖(u : E)‖ ^ 2 ≤
      (inner ℂ (u : E) (A r j u)).re)
    (helectric : ∀ r (u : HilbertProduct σ E),
      0 ≤ (inner ℂ u (electric r u)).re)
    (hholding : ∀ r (u : HilbertProduct σ E),
      0 ≤ (inner ℂ u (holding r u)).re)
    (u : (NativePhotonUnboundedDirectSum.operator
      (fun r => boundedPerturb (productOperator (A r))
        (electric r + holding r))).domain) :
    c * ‖(u : NativePhotonUnboundedDirectSum.Carrier ι (HilbertProduct σ E))‖ ^ 2 ≤
      (inner ℂ (u : NativePhotonUnboundedDirectSum.Carrier ι (HilbertProduct σ E))
        (NativePhotonUnboundedDirectSum.operator
          (fun r => boundedPerturb (productOperator (A r))
            (electric r + holding r)) u)).re := by
  exact NativePhotonDirectSumLowerBound.operator_lower_bound _ c
    (fun r => bounded_positive_lower_bound (productOperator (A r))
      (electric r) (holding r) c (product_lower_bound (A r) c (hA r))
      (helectric r) (hholding r)) u
end GenericAssembly

end RecognitionPhysics.Derivation.Foundation.NativePhotonUniformDiagonalFormAssembly
