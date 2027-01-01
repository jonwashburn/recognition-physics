import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.PotentialPeak

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

def climbStep {n : ℕ} (A : Fin n → Fin n → ℝ) (φ : Fin n → ℝ) (x y : Fin n) : Prop := 0 < A x y ∧ φ x ≤ φ y

theorem potential_climbs_to_the_charge {n : ℕ} (A : Fin n → Fin n → ℝ) (g : Fin n → ℝ) (φ : Fin n → ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hg : ∀ i, 0 ≤ g i) (hR : ReachesBalance A g) (a : Fin n) (q : ℝ) (hq : 0 < q)
    (hsrc : ∀ i, groundedOut A g φ i = if i = a then q else 0) (i : Fin n) (hi : 0 < φ i) :
    Relation.ReflTransGen (climbStep A φ) i a := by
  classical
  have hpos : ∀ j, 0 ≤ groundedOut A g φ j := by
    intro j; rw [hsrc j]; split_ifs <;> linarith
  have hnn := turnPotential_nonneg A g φ hA hg hR hpos
  by_contra hna
  set R := Finset.univ.filter (fun x => Relation.ReflTransGen (climbStep A φ) i x) with hRdef
  have hiR : i ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  obtain ⟨k, hkR, hk⟩ := Finset.exists_max_image R φ ⟨i, hiR⟩
  have hM : φ i ≤ φ k := hk i hiR
  set S := R.filter (fun x => φ x = φ k) with hSdef
  have hkS : k ∈ S := Finset.mem_filter.mpr ⟨hkR, rfl⟩
  have key : ∀ x ∈ S, g x * φ x = 0 ∧ ∀ y, 0 < A x y → y ∈ S := by
    intro x hx
    have hxR : x ∈ R := (Finset.mem_filter.mp hx).1
    have hxM : φ x = φ k := (Finset.mem_filter.mp hx).2
    have hreach : Relation.ReflTransGen (climbStep A φ) i x := (Finset.mem_filter.mp hxR).2
    have hxa : x ≠ a := by
      rintro rfl
      exact hna hreach
    have hle : ∀ y, 0 < A x y → φ y ≤ φ x := by
      intro y hy
      by_contra hlt
      push_neg at hlt
      have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach.tail ⟨hy, hlt.le⟩⟩
      have := hk y hyR
      linarith
    have h0 := hsrc x
    rw [if_neg hxa] at h0
    unfold groundedOut at h0
    have hterm : ∀ y ∈ (Finset.univ : Finset (Fin n)), 0 ≤ A x y * (φ x - φ y) := by
      intro y _
      rcases (hA x y).lt_or_eq with h | h
      · exact mul_nonneg (hA x y) (by linarith [hle y h])
      · rw [← h, zero_mul]
    have hsum_nn : 0 ≤ netOut A φ x := Finset.sum_nonneg hterm
    have hg_nn : 0 ≤ g x * φ x := mul_nonneg (hg x) (hnn x)
    have hsum0 : netOut A φ x = 0 := by linarith
    refine ⟨by linarith, ?_⟩
    intro y hy
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hsum0 y (Finset.mem_univ _)
    have hyx : φ y = φ x := by
      rcases mul_eq_zero.mp hall with h | h
      · exact absurd h (ne_of_gt hy)
      · linarith
    have hyR : y ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach.tail ⟨hy, hyx.ge⟩⟩
    exact Finset.mem_filter.mpr ⟨hyR, by rw [hyx, hxM]⟩
  obtain ⟨x, hxS, hgx⟩ := hR S ⟨k, hkS⟩ (fun x hx y hy => (key x hx).2 y hy)
  have h1 := (key x hxS).1
  have hxM : φ x = φ k := (Finset.mem_filter.mp hxS).2
  have hx0 : φ x = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · linarith
    · exact h
  linarith

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
