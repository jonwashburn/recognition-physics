import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.PullIsPotential

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

noncomputable def groundedOut {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (φ : Fin n → ℝ) (i : Fin n) : ℝ :=
  netOut A φ i + g i * φ i

def ReachesBalance {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → (∀ i ∈ S, ∀ j, 0 < A i j → j ∈ S) → ∃ i ∈ S, 0 < g i

theorem turnPotential_nonneg {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (φ : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hg : ∀ i, 0 ≤ g i) (hR : ReachesBalance A g)
    (hsrc : ∀ i, 0 ≤ groundedOut A g φ i) : ∀ i, 0 ≤ φ i := by
  by_contra hneg
  push_neg at hneg
  obtain ⟨i₀, hi₀⟩ := hneg
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ φ hne
  set m := φ k with hm_def
  have hm : m < 0 := lt_of_le_of_lt (hk i₀ (Finset.mem_univ _)) hi₀
  set S := Finset.univ.filter (fun i => φ i = m) with hS
  have hSne : S.Nonempty := ⟨k, by simp [hS, hm_def]⟩

  have key : ∀ i ∈ S, g i = 0 ∧ ∀ j, 0 < A i j → φ j = m := by
    intro i hi
    have hφi : φ i = m := by simpa [hS] using hi
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)), A i j * (φ i - φ j) ≤ 0 := by
      intro j _
      have : φ i - φ j ≤ 0 := by rw [hφi]; linarith [hk j (Finset.mem_univ _)]
      exact mul_nonpos_of_nonneg_of_nonpos (hA i j) this
    have hsum_le : netOut A φ i ≤ 0 := Finset.sum_nonpos hterm
    have hg_le : g i * φ i ≤ 0 := by rw [hφi]; exact mul_nonpos_of_nonneg_of_nonpos (hg i) hm.le
    have h0 := hsrc i
    unfold groundedOut at h0
    have hsum0 : netOut A φ i = 0 := by linarith
    have hg0 : g i * φ i = 0 := by linarith
    refine ⟨?_, ?_⟩
    · rcases mul_eq_zero.mp hg0 with h | h
      · exact h
      · exfalso; rw [hφi] at h; linarith
    · intro j hj
      have hall := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp hsum0 j (Finset.mem_univ _)
      rcases mul_eq_zero.mp hall with h | h
      · exact absurd h (ne_of_gt hj)
      · rw [← hφi]; linarith
  have hclosed : ∀ i ∈ S, ∀ j, 0 < A i j → j ∈ S := by
    intro i hi j hj
    simp [hS, (key i hi).2 j hj]
  obtain ⟨i, hiS, hgi⟩ := hR S hSne hclosed
  linarith [(key i hiS).1]

theorem like_charges_never_pull_together {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (φ : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hg : ∀ i, 0 ≤ g i) (hR : ReachesBalance A g) (a b : Fin n) (q₁ q₂ : ℝ)
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hsrc : ∀ i, groundedOut A g φ i = if i = a then q₁ else 0) :
    0 ≤ φ b ∧ 0 ≤ 2 * (q₂ * φ b) := by
  have hpos : ∀ i, 0 ≤ groundedOut A g φ i := by
    intro i; rw [hsrc i]; split_ifs <;> linarith
  have hb := turnPotential_nonneg A g φ hA hg hR hpos b
  exact ⟨hb, by have := mul_nonneg hq₂ hb; linarith⟩

theorem opposite_charges_never_push_apart {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (φ : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hg : ∀ i, 0 ≤ g i) (hR : ReachesBalance A g) (a b : Fin n) (q₁ q₂ : ℝ)
    (hq₁ : 0 ≤ q₁) (hq₂ : q₂ ≤ 0) (hsrc : ∀ i, groundedOut A g φ i = if i = a then q₁ else 0) :
    2 * (q₂ * φ b) ≤ 0 := by
  have hpos : ∀ i, 0 ≤ groundedOut A g φ i := by
    intro i; rw [hsrc i]; split_ifs <;> linarith
  have hb := turnPotential_nonneg A g φ hA hg hR hpos b
  have := mul_nonpos_of_nonpos_of_nonneg hq₂ hb
  linarith

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
