import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.WilsonGraphLocalization
open scoped BigOperators
noncomputable section
variable {V : Type*} [Fintype V]

def laplacian (c : V → V → ℝ) (v : V → ℝ) (x : V) : ℝ :=
  ∑ y, c x y * (v x - v y)
def energy (c : V → V → ℝ) (v : V → ℝ) : ℝ :=
  (1/2) * ∑ x, ∑ y, c x y * (v x-v y)^2

theorem green_identity (c : V → V → ℝ) (hc : ∀ x y, c x y = c y x)
    (u v : V → ℝ) :
    (∑ x, u x * laplacian c v x) =
      (1/2) * ∑ x, ∑ y, c x y * (u x-u y) * (v x-v y) := by
  have hs : (∑ x, ∑ y, c x y * u y * (v y-v x)) =
      ∑ x, ∑ y, c x y * u x * (v x-v y) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    rw [hc y x]
  have he : (∑ x, ∑ y, c x y * (u x-u y) * (v x-v y)) =
      (∑ x, ∑ y, c x y * u x * (v x-v y)) +
        ∑ x, ∑ y, c x y * u y * (v y-v x) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    ring
  rw [he, hs]
  have hi : (∑ x, u x * laplacian c v x) =
      ∑ x, ∑ y, c x y * u x * (v x-v y) := by
    simp only [laplacian, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    ring
  rw [hi]
  ring

theorem localization_identity (c : V → V → ℝ) (hc : ∀ x y, c x y = c y x)
    (η v : V → ℝ) :
    energy c (fun x => η x * v x) =
      (∑ x, η x^2 * v x * laplacian c v x) +
        (1/2) * ∑ x, ∑ y, c x y * v x * v y * (η x-η y)^2 := by
  rw [green_identity c hc (fun x => η x^2*v x) v]
  unfold energy
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y hy
  ring

theorem caccioppoli (c : V → V → ℝ) (hc : ∀ x y, c x y = c y x)
    (hn : ∀ x y, 0 ≤ c x y) (η v f : V → ℝ)
    (hv : ∀ x, laplacian c v x = f x) (hf : ∀ x, η x * f x = 0) :
    energy c (fun x => η x*v x) ≤
      (1/4) * ∑ x, ∑ y, c x y * (v x^2+v y^2) * (η x-η y)^2 := by
  rw [localization_identity c hc]
  have hz : (∑ x, η x^2 * v x * laplacian c v x) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [hv, show η x^2 * v x * f x = η x*v x*(η x*f x) by ring, hf, mul_zero]
  rw [hz, zero_add]
  have hsum : (∑ x, ∑ y, c x y * v x * v y * (η x-η y)^2) ≤
      (1/2) * ∑ x, ∑ y, c x y * (v x^2+v y^2) * (η x-η y)^2 := by
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    have hp := mul_nonneg (hn x y) (sq_nonneg (η x-η y))
    have hb := mul_le_mul_of_nonneg_left
      (show v x*v y ≤ (v x^2+v y^2)/2 by nlinarith [sq_nonneg (v x-v y)]) hp
    nlinarith only [hb]
  linarith

end
end RecognitionPhysics.Derivation.Foundation.WilsonGraphLocalization
