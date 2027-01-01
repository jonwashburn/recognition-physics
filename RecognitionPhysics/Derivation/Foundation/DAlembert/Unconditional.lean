import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Cost.FunctionalEquation

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace DAlembert
namespace Unconditional

open Real Cost FunctionalEquation

theorem J_computes_P :
    ∀ x y : ℝ, 0 < x → 0 < y →
      Cost.Jcost (x * y) + Cost.Jcost (x / y) =
      2 * Cost.Jcost x * Cost.Jcost y + 2 * Cost.Jcost x + 2 * Cost.Jcost y := by
  intro x y hx hy

  let t := Real.log x
  let u := Real.log y
  have ht : Real.exp t = x := Real.exp_log hx
  have hu : Real.exp u = y := Real.exp_log hy

  have h_cosh := Jcost_cosh_add_identity t u

  simp only [G] at h_cosh
  have h1 : Real.exp (t + u) = x * y := by rw [Real.exp_add, ht, hu]
  have h2 : Real.exp (t - u) = x / y := by rw [Real.exp_sub, ht, hu]
  rw [h1, h2, ht, hu] at h_cosh

  calc Cost.Jcost (x * y) + Cost.Jcost (x / y)
      = 2 * (Cost.Jcost x * Cost.Jcost y) + 2 * (Cost.Jcost x + Cost.Jcost y) := h_cosh
    _ = 2 * Cost.Jcost x * Cost.Jcost y + 2 * Cost.Jcost x + 2 * Cost.Jcost y := by ring

theorem P_determined_on_range (P : ℝ → ℝ → ℝ)
    (hCons : ∀ x y : ℝ, 0 < x → 0 < y →
      Cost.Jcost (x * y) + Cost.Jcost (x / y) = P (Cost.Jcost x) (Cost.Jcost y)) :
    ∀ x y : ℝ, 0 < x → 0 < y →
      P (Cost.Jcost x) (Cost.Jcost y) =
      2 * Cost.Jcost x * Cost.Jcost y + 2 * Cost.Jcost x + 2 * Cost.Jcost y := by
  intro x y hx hy
  rw [← hCons x y hx hy]
  exact J_computes_P x y hx hy

theorem J_surjective_nonneg :
    ∀ v : ℝ, 0 ≤ v → ∃ x : ℝ, 0 < x ∧ Cost.Jcost x = v := by
  intro v hv

  by_cases hv0 : v = 0
  · use 1
    constructor
    · exact one_pos
    · simp [Cost.Jcost, hv0]
  ·
    have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    let discriminant := (2*v + 2)^2 - 4
    have h_disc_pos : 0 < discriminant := by
      simp only [discriminant]
      have h1 : (2*v + 2)^2 = 4*v^2 + 8*v + 4 := by ring
      rw [h1]
      have h2 : 4*v^2 + 8*v + 4 - 4 = 4*v^2 + 8*v := by ring
      rw [h2]
      have h3 : 4*v^2 + 8*v = 4*v*(v + 2) := by ring
      rw [h3]
      apply mul_pos
      · linarith
      · linarith
    let x := (2*v + 2 + Real.sqrt discriminant) / 2
    have hx_pos : 0 < x := by
      simp only [x]
      apply div_pos
      · have h1 : 0 < 2*v + 2 := by linarith
        have h2 : 0 ≤ Real.sqrt discriminant := Real.sqrt_nonneg _
        linarith
      · linarith
    use x
    constructor
    · exact hx_pos
    ·
      simp only [Cost.Jcost, x]

      have hx_ne : x ≠ 0 := hx_pos.ne'
      have h_quad : x^2 - (2*v + 2)*x + 1 = 0 := by
        simp only [x]
        have h_sqrt_sq : Real.sqrt discriminant ^ 2 = discriminant :=
          Real.sq_sqrt (le_of_lt h_disc_pos)
        field_simp
        simp only [discriminant] at h_sqrt_sq ⊢
        ring_nf
        ring_nf at h_sqrt_sq
        linarith

      have h_sum : x + x⁻¹ = 2*v + 2 := by
        have h1 : x^2 + 1 = (2*v + 2)*x := by linarith [h_quad]
        field_simp at h1 ⊢
        linarith
      calc (x + x⁻¹) / 2 - 1 = (2*v + 2) / 2 - 1 := by rw [h_sum]
        _ = v + 1 - 1 := by ring
        _ = v := by ring

theorem P_determined_nonneg (P : ℝ → ℝ → ℝ)
    (hCons : ∀ x y : ℝ, 0 < x → 0 < y →
      Cost.Jcost (x * y) + Cost.Jcost (x / y) = P (Cost.Jcost x) (Cost.Jcost y)) :
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → P u v = 2*u*v + 2*u + 2*v := by
  intro u v hu hv
  obtain ⟨x, hx_pos, hx_eq⟩ := J_surjective_nonneg u hu
  obtain ⟨y, hy_pos, hy_eq⟩ := J_surjective_nonneg v hv
  have h := P_determined_on_range P hCons x y hx_pos hy_pos
  rw [hx_eq, hy_eq] at h
  exact h

theorem rcl_unconditional (P : ℝ → ℝ → ℝ)
    (hCons : ∀ x y : ℝ, 0 < x → 0 < y →
      Cost.Jcost (x * y) + Cost.Jcost (x / y) = P (Cost.Jcost x) (Cost.Jcost y)) :
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → P u v = 2*u*v + 2*u + 2*v :=
  P_determined_nonneg P hCons

theorem complete_forcing_chain :

    (∀ x : ℝ, 0 < x → Cost.Jcost x = (x + x⁻¹) / 2 - 1) ∧

    (∀ t u : ℝ, G Cost.Jcost (t + u) + G Cost.Jcost (t - u) =
      2 * (G Cost.Jcost t * G Cost.Jcost u) + 2 * (G Cost.Jcost t + G Cost.Jcost u)) ∧

    (∀ x y : ℝ, 0 < x → 0 < y →
      Cost.Jcost (x * y) + Cost.Jcost (x / y) =
      2 * Cost.Jcost x * Cost.Jcost y + 2 * Cost.Jcost x + 2 * Cost.Jcost y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Cost.Jcost]
  · exact Jcost_cosh_add_identity
  · exact J_computes_P

theorem P_uniqueness (P Q : ℝ → ℝ → ℝ)
    (hP : ∀ x y : ℝ, 0 < x → 0 < y →
      Cost.Jcost (x * y) + Cost.Jcost (x / y) = P (Cost.Jcost x) (Cost.Jcost y))
    (hQ : ∀ x y : ℝ, 0 < x → 0 < y →
      Cost.Jcost (x * y) + Cost.Jcost (x / y) = Q (Cost.Jcost x) (Cost.Jcost y)) :
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → P u v = Q u v := by
  intro u v hu hv
  have hP' := rcl_unconditional P hP u v hu hv
  have hQ' := rcl_unconditional Q hQ u v hu hv
  rw [hP', hQ']

end Unconditional
end DAlembert
end Foundation
end RecognitionPhysics.Derivation
