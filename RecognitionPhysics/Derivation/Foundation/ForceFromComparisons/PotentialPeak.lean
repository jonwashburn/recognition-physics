import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.TurnPotentialSign

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

theorem potential_peaks_at_the_charge {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (φ : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hg : ∀ i, 0 ≤ g i) (hR : ReachesBalance A g) (a : Fin n) (q : ℝ) (hq : 0 < q)
    (hsrc : ∀ i, groundedOut A g φ i = if i = a then q else 0) : ∀ i, φ i ≤ φ a := by
  have hpos : ∀ i, 0 ≤ groundedOut A g φ i := by
    intro i; rw [hsrc i]; split_ifs <;> linarith
  have hnn := turnPotential_nonneg A g φ hA hg hR hpos
  by_contra hcon
  push_neg at hcon
  obtain ⟨i₀, hi₀⟩ := hcon
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ φ ⟨i₀, Finset.mem_univ _⟩
  set M := φ k with hM
  have haM : φ a < M := lt_of_lt_of_le hi₀ (hk i₀ (Finset.mem_univ _))
  set S := Finset.univ.filter (fun i => φ i = M) with hS
  have key : ∀ i ∈ S, g i * φ i = 0 ∧ ∀ j, 0 < A i j → φ j = M := by
    intro i hi
    have hφi : φ i = M := by simpa [hS] using hi
    have hia : i ≠ a := by
      intro h
      rw [h] at hφi
      linarith
    have h0 := hsrc i
    rw [if_neg hia] at h0
    unfold groundedOut at h0
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ A i j * (φ i - φ j) := by
      intro j _
      have : 0 ≤ φ i - φ j := by rw [hφi]; linarith [hk j (Finset.mem_univ _)]
      exact mul_nonneg (hA i j) this
    have hsum_nn : 0 ≤ netOut A φ i := Finset.sum_nonneg hterm
    have hg_nn : 0 ≤ g i * φ i := mul_nonneg (hg i) (hnn i)
    have hsum0 : netOut A φ i = 0 := by linarith
    refine ⟨by linarith, ?_⟩
    intro j hj
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0 j (Finset.mem_univ _)
    rcases mul_eq_zero.mp hall with h | h
    · exact absurd h (ne_of_gt hj)
    · rw [← hφi]; linarith
  have hclosed : ∀ i ∈ S, ∀ j, 0 < A i j → j ∈ S := by
    intro i hi j hj
    simp [hS, (key i hi).2 j hj]
  obtain ⟨i, hiS, hgi⟩ := hR S ⟨k, by simp [hS, hM]⟩ hclosed
  have hφi : φ i = M := by simpa [hS] using hiS
  have hM0 : M = 0 := by
    have h1 := (key i hiS).1
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · rw [← hφi]; exact h
  have hall0 : ∀ j, φ j = 0 := by
    intro j
    have h1 := hk j (Finset.mem_univ _)
    have h2 := hnn j
    linarith
  have ha := hsrc a
  rw [if_pos rfl] at ha
  unfold groundedOut netOut at ha
  simp only [hall0, sub_self, mul_zero, Finset.sum_const_zero, zero_add] at ha
  linarith

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
