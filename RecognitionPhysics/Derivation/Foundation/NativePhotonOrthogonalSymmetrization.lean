import RecognitionPhysics.Derivation.Foundation.NativePhotonSymmetrization
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonOrthogonalSymmetrization

open NativePhotonFreeField NativePhotonBosonicSector NativePhotonSymmetrization
open scoped BigOperators InnerProductSpace

noncomputable section

def permutationIsometry (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    RawSector n →ₗᵢ[ℂ] RawSector n where
  toLinearMap := (permutation n σ).toLinearMap
  norm_map' := permutation_norm n σ

theorem permutation_inner (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f g : RawSector n) :
    inner ℂ (permutation n σ f) g = inner ℂ f (permutation n σ⁻¹ g) := by
  have h := (permutationIsometry n σ).inner_map_map f (permutation n σ⁻¹ g)
  change inner ℂ (permutation n σ f) (permutation n σ (permutation n σ⁻¹ g)) =
    inner ℂ f (permutation n σ⁻¹ g) at h
  rw [permutation_mul, mul_inv_cancel, permutation_one] at h
  exact h

theorem permutation_adjoint (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permutation n σ).adjoint = permutation n σ⁻¹ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  simpa only [inv_inv] using permutation_inner n σ⁻¹ f g

theorem symmetrizer_inner (n : ℕ) (f g : RawSector n) :
    inner ℂ (symmetrizer n f) g = inner ℂ f (symmetrizer n g) := by
  rw [symmetrizer_apply, symmetrizer_apply, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum]
  simp only [map_inv₀, map_natCast]
  congr 1
  simp only [permutation_inner]
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ => inner ℂ f (permutation n σ g))

theorem symmetrizer_adjoint (n : ℕ) :
    (symmetrizer n).adjoint = symmetrizer n :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr (symmetrizer_inner n)).symm

theorem inner_symmetrizer_of_symmetric (n : ℕ) (f g : RawSector n)
    (hg : g ∈ symmetricSubmodule n) :
    inner ℂ (symmetrizer n f) g = inner ℂ f g := by
  rw [symmetrizer_inner, symmetrizer_fixes n g hg]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonOrthogonalSymmetrization
