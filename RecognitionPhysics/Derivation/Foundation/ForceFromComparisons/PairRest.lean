import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

open Quaternion

theorem pair_rest_kept (ψ : Matrix (Fin 1) (Fin 2) ℍ[ℝ]) (H : Matrix (Fin 2) (Fin 1) ℍ[ℝ])
    (M N : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (hMN : M * N = 1) : (ψ * M) * (N * H) = ψ * H := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc M N H, hMN, Matrix.one_mul]

theorem pair_turn_leaves_held_pair_still_iff (H : Matrix (Fin 2) (Fin 1) ℍ[ℝ]) (M N : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (hMN : M * N = 1) (hNM : N * M = 1) : N * H = H ↔ M * H = H := by
  constructor
  · intro h
    calc M * H = M * (N * H) := by rw [h]
      _ = H := by rw [← Matrix.mul_assoc, hMN, Matrix.one_mul]
  · intro h
    calc N * H = N * (M * H) := by rw [h]
      _ = H := by rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]

theorem pair_hop_kept (b : ℍ[ℝ]) (ψ : Matrix (Fin 1) (Fin 2) ℍ[ℝ]) (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    (b • ψ) * M = b • (ψ * M) :=
  Matrix.smul_mul b ψ M

theorem pair_turn_keeps_links_if_entries_commute (u : ℍ[ℝ]) (ψ : Matrix (Fin 1) (Fin 2) ℍ[ℝ])
    (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (h : ∀ k j, u * M k j = M k j * u) :
    (ψ.map (· * u)) * M = (ψ * M).map (· * u) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_assoc, h k j, ← mul_assoc]

theorem commutes_with_i_and_j_is_real (x : ℍ[ℝ]) (hi : x * ⟨0, 1, 0, 0⟩ = ⟨0, 1, 0, 0⟩ * x)
    (hj : x * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 1, 0⟩ * x) : x.imI = 0 ∧ x.imJ = 0 ∧ x.imK = 0 := by
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imJ) hi
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imK) hi
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) hj
  simp only [Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem pair_turn_keeping_all_links_is_real (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    (h : ∀ u : ℍ[ℝ], u * star u = 1 → ∀ k j, u * M k j = M k j * u) (k j : Fin 2) :
    (M k j).imI = 0 ∧ (M k j).imJ = 0 ∧ (M k j).imK = 0 := by
  apply commutes_with_i_and_j_is_real
  · exact (h ⟨0, 1, 0, 0⟩ (by ext <;> simp) k j).symm
  · exact (h ⟨0, 0, 1, 0⟩ (by ext <;> simp) k j).symm

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
