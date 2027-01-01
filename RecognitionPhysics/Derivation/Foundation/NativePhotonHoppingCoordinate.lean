import RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPosting

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPosting

open NativePhotonUnboundedDirectSum
open scoped BigOperators
set_option autoImplicit false

variable {ι E κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (shift : κ → ι ≃ ι) (unitary : κ → ι → E ≃ₗᵢ[ℂ] E) (weight : κ → ℝ)

theorem hopping_coordinate (ψ : Carrier ι E) (i : ι) :
    hopping shift unitary weight ψ i = ∑ d, (weight d : ℂ) •
      (posting (shift d) (unitary d) ψ i +
        (posting (shift d) (unitary d)).symm ψ i) := by
  have hi := congrArg (fun x : Carrier ι E => x i)
    (hopping_apply shift unitary weight ψ)
  simpa only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
    Pi.smul_apply, lp.coeFn_add, Pi.add_apply] using hi

theorem hopping_two_precursors (ψ : Carrier ι E) (i : ι)
    (d₀ d₁ : κ) (u v : E)
    (hf : ∀ d, posting (shift d) (unitary d) ψ i = if d = d₀ then u else 0)
    (hr : ∀ d, (posting (shift d) (unitary d)).symm ψ i =
      if d = d₁ then v else 0) :
    hopping shift unitary weight ψ i =
      (weight d₀ : ℂ) • u + (weight d₁ : ℂ) • v := by
  classical
  rw [hopping_coordinate]
  simp only [hf, hr, smul_add, Finset.sum_add_distrib]
  have hforward : (∑ d, (weight d : ℂ) • (if d = d₀ then u else 0)) =
      (weight d₀ : ℂ) • u := by
    rw [Finset.sum_eq_single d₀]
    · rw [if_pos rfl]
    · intro d _ hd
      rw [if_neg hd, smul_zero]
    · intro hd
      exact (hd (Finset.mem_univ d₀)).elim
  have hreverse : (∑ d, (weight d : ℂ) • (if d = d₁ then v else 0)) =
      (weight d₁ : ℂ) • v := by
    rw [Finset.sum_eq_single d₁]
    · rw [if_pos rfl]
    · intro d _ hd
      rw [if_neg hd, smul_zero]
    · intro hd
      exact (hd (Finset.mem_univ d₁)).elim
  exact congrArg₂ (fun x y : E => x + y) hforward hreverse

end RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPosting
