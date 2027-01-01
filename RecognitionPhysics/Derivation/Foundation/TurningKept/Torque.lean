import Mathlib
import RecognitionPhysics.Derivation.Foundation.TurningKept.TurnPairing

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

open Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def turnAt (S : Matrix ι ι ℝ) (p c : ι → ℝ) (i : ι) : ℝ := p i * (S *ᵥ c) i

def turnCurrent (S B : Matrix ι ι ℝ) (p c : ι → ℝ) (i j : ι) : ℝ :=
  2 * (S * B) i j * c i * c j - S i j * (c i * p j + p i * c j)

theorem turnAt_sum (S : Matrix ι ι ℝ) (p c : ι → ℝ) : ∑ i, turnAt S p c i = pairM S p c := by
  simp [turnAt, pairM, dotProduct]

theorem local_turning_balance (S B : Matrix ι ι ℝ) (p c : ι → ℝ) (i : ι) :
    turnAt S c (stepM B p c) i - turnAt S p c i = ∑ j, turnCurrent S B p c i j := by
  unfold turnAt turnCurrent stepM
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [mul_sub]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem turn_current_antisymm (S B : Matrix ι ι ℝ) (hS : Sᵀ = -S) (hB : Bᵀ = B) (hc : S * B = B * S)
    (p c : ι → ℝ) (i j : ι) : turnCurrent S B p c i j = -turnCurrent S B p c j i := by
  have hSB : (S * B)ᵀ = -(S * B) := by rw [Matrix.transpose_mul, hS, hB, Matrix.mul_neg, hc]
  have h1 : (S * B) j i = -(S * B) i j := by
    have := congrFun (congrFun hSB i) j
    simpa [Matrix.transpose_apply] using this
  have h2 : S j i = -S i j := by
    have := congrFun (congrFun hS i) j
    simpa [Matrix.transpose_apply] using this
  unfold turnCurrent
  rw [h1, h2]
  ring

theorem part_sum_antisymm (H : ι → ι → ℝ) (hH : ∀ i j, H i j = -H j i) (A : Finset ι) :
    ∑ i ∈ A, ∑ j, H i j = ∑ i ∈ A, ∑ j ∈ Aᶜ, H i j := by
  have hin : ∑ i ∈ A, ∑ j ∈ A, H i j = 0 := by
    have h := Finset.sum_comm (s := A) (t := A) (f := fun i j => H i j)
    have h2 : ∑ i ∈ A, ∑ j ∈ A, H i j = -∑ j ∈ A, ∑ i ∈ A, H i j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun j _ => hH i j)
    linarith
  have hsplit : ∀ i, ∑ j, H i j = ∑ j ∈ A, H i j + ∑ j ∈ Aᶜ, H i j :=
    fun i => (Finset.sum_add_sum_compl A (H i)).symm
  simp_rw [hsplit, Finset.sum_add_distrib, hin, zero_add]

theorem part_turning_is_boundary_flow (S B : Matrix ι ι ℝ) (hS : Sᵀ = -S) (hB : Bᵀ = B) (hc : S * B = B * S)
    (p c : ι → ℝ) (A : Finset ι) :
    ∑ i ∈ A, (turnAt S c (stepM B p c) i - turnAt S p c i) = ∑ i ∈ A, ∑ j ∈ Aᶜ, turnCurrent S B p c i j := by
  rw [Finset.sum_congr rfl (fun i _ => local_turning_balance S B p c i)]
  exact part_sum_antisymm _ (turn_current_antisymm S B hS hB hc p c) A

theorem isolated_part_keeps_turning (S B : Matrix ι ι ℝ) (hS : Sᵀ = -S) (hB : Bᵀ = B) (hc : S * B = B * S)
    (p c : ι → ℝ) (A : Finset ι) (hcut : ∀ i ∈ A, ∀ j ∈ Aᶜ, S i j = 0 ∧ (S * B) i j = 0) :
    ∑ i ∈ A, turnAt S c (stepM B p c) i = ∑ i ∈ A, turnAt S p c i := by
  have h := part_turning_is_boundary_flow S B hS hB hc p c A
  have hz : ∑ i ∈ A, ∑ j ∈ Aᶜ, turnCurrent S B p c i j = 0 := by
    refine Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => ?_))
    obtain ⟨h1, h2⟩ := hcut i hi j hj
    simp [turnCurrent, h1, h2]
  rw [hz, Finset.sum_sub_distrib] at h
  linarith

section Turned

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem turnDir_no_crossing (ρ : G ≃+ G) (A : Finset G) (hA : ∀ x, x ∈ A ↔ ρ x ∈ A) (i j : G) (hi : i ∈ A)
    (hj : j ∈ Aᶜ) : turnDir (relabel ρ) i j = 0 := by
  have hj' : j ∉ A := Finset.mem_compl.mp hj
  have h1 : j ≠ ρ i := fun h => hj' (h ▸ (hA i).mp hi)
  have h2 : i ≠ ρ j := fun h => hj' ((hA j).mpr (h ▸ hi))
  simp [turnDir, relabel, Matrix.transpose_apply, h1, h2]

theorem turned_part_crossing (ρ : G ≃+ G) (B : Matrix G G ℝ) (p c : G → ℝ) (A : Finset G)
    (hA : ∀ x, x ∈ A ↔ ρ x ∈ A) :
    ∑ i ∈ A, ∑ j ∈ Aᶜ, turnCurrent (turnDir (relabel ρ)) B p c i j =
      ∑ i ∈ A, ∑ j ∈ Aᶜ, 2 * (turnDir (relabel ρ) * B) i j * c i * c j := by
  refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => ?_))
  simp [turnCurrent, turnDir_no_crossing ρ A hA i j hi hj]

end Turned

end

end RecognitionPhysics.Derivation.Foundation.TurningKept
