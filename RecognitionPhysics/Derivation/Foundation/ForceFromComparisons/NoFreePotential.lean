import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.TurnPotentialSign

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

theorem reachesBalance_iff_no_source_free {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (hA : ∀ i j, 0 ≤ A i j)
    (hsym : ∀ i j, A i j = A j i) (hg : ∀ i, 0 ≤ g i) :
    ReachesBalance A g ↔ ∀ φ : Fin n → ℝ, (∀ i, groundedOut A g φ i = 0) → φ = 0 := by
  classical
  constructor
  · intro hR φ hφ
    have h1 := turnPotential_nonneg A g φ hA hg hR (fun i => by rw [hφ i])
    have hneg : ∀ i, groundedOut A g (fun j => -φ j) i = 0 := by
      intro i
      have e := hφ i
      unfold groundedOut netOut at e ⊢
      have : ∑ j, A i j * (-φ i - -φ j) + g i * -φ i = -(∑ j, A i j * (φ i - φ j) + g i * φ i) := by
        rw [neg_add, ← Finset.sum_neg_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro j _
          ring
        · ring
      rw [this, e, neg_zero]
    have h2 := turnPotential_nonneg A g (fun j => -φ j) hA hg hR (fun i => by rw [hneg i])
    funext i
    have a := h1 i
    have b := h2 i
    simp only [Pi.zero_apply]
    linarith
  · intro hU S hSne hclosed
    by_contra hno
    push_neg at hno
    set φ : Fin n → ℝ := fun i => if i ∈ S then 1 else 0 with hφdef
    have hgS : ∀ i ∈ S, g i = 0 := fun i hi => le_antisymm (hno i hi) (hg i)
    have hzero : ∀ i, groundedOut A g φ i = 0 := by
      intro i
      unfold groundedOut netOut
      by_cases hi : i ∈ S
      · have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)), A i j * (φ i - φ j) = 0 := by
          intro j _
          rcases (hA i j).lt_or_eq with hpos | heq
          · have hj : j ∈ S := hclosed i hi j hpos
            simp [hφdef, hi, hj]
          · rw [← heq, zero_mul]
        rw [Finset.sum_eq_zero hterm, hgS i hi, zero_mul, add_zero]
      · have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)), A i j * (φ i - φ j) = 0 := by
          intro j _
          by_cases hj : j ∈ S
          · have hAji : A j i = 0 := by
              rcases (hA j i).lt_or_eq with hpos | heq
              · exact absurd (hclosed j hj i hpos) hi
              · exact heq.symm
            rw [hsym i j, hAji, zero_mul]
          · simp [hφdef, hi, hj]
        rw [Finset.sum_eq_zero hterm]
        simp [hφdef, hi]
    have h0 := hU φ hzero
    obtain ⟨k, hk⟩ := hSne
    have hk1 : φ k = 1 := by simp [hφdef, hk]
    have : φ k = 0 := by rw [h0]; rfl
    linarith

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
