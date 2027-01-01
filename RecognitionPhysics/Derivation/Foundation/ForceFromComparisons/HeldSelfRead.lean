import Mathlib
import RecognitionPhysics.Derivation.Cost

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.HeldSelfRead

open RecognitionPhysics.Derivation.Cost

noncomputable section

def heldSelfCost (W x : ℝ) : ℝ := W * Jcost x

def heldPotential (W v h : ℝ) : ℝ := W * Jlog (h / v)

def heldRestSq (W v : ℝ) : ℝ := W / v ^ 2

theorem heldPotential_eq_cosh (W v h : ℝ) : heldPotential W v h = W * (Real.cosh (h / v) - 1) := by
  unfold heldPotential
  rw [Jlog_as_cosh]

theorem heldPotential_eq_selfCost (W v h : ℝ) : heldPotential W v h = heldSelfCost W (Real.exp (h / v)) := rfl

theorem heldPotential_zero (W v : ℝ) : heldPotential W v 0 = 0 := by
  rw [heldPotential_eq_cosh, zero_div, Real.cosh_zero, sub_self, mul_zero]

theorem heldPotential_nonneg (W v h : ℝ) (hW : 0 ≤ W) : 0 ≤ heldPotential W v h :=
  mul_nonneg hW (Jlog_nonneg _)

theorem heldPotential_eq_zero_iff (W v h : ℝ) (hW : 0 < W) (hv : v ≠ 0) : heldPotential W v h = 0 ↔ h = 0 := by
  unfold heldPotential
  rw [mul_eq_zero, Jlog_eq_zero_iff, div_eq_zero_iff]
  constructor
  · rintro (h0 | h0 | h0)
    · exact absurd h0 hW.ne'
    · exact h0
    · exact absurd h0 hv
  · intro h0
    exact Or.inr (Or.inl h0)

theorem heldPotential_even (W v h : ℝ) : heldPotential W v (-h) = heldPotential W v h := by
  rw [heldPotential_eq_cosh, heldPotential_eq_cosh, neg_div, Real.cosh_neg]

theorem heldPotential_hasDerivAt (W v h : ℝ) :
    HasDerivAt (heldPotential W v) (W * Real.sinh (h / v) / v) h := by
  have e : heldPotential W v = fun h => W * (Real.cosh (h / v) - 1) := funext (heldPotential_eq_cosh W v)
  rw [e]
  have h1 : HasDerivAt (fun h : ℝ => h / v) (1 / v) h := (hasDerivAt_id h).div_const v
  have h2 := (Real.hasDerivAt_cosh (h / v)).comp h h1
  have h3 := (h2.sub_const 1).const_mul W
  convert h3 using 1
  ring

theorem heldPotential_deriv_hasDerivAt (W v : ℝ) :
    HasDerivAt (fun h => W * Real.sinh (h / v) / v) (heldRestSq W v) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => h / v) (1 / v) 0 := (hasDerivAt_id (0 : ℝ)).div_const v
  have h2 := (Real.hasDerivAt_sinh (0 / v)).comp (0 : ℝ) h1
  have h3 := (h2.const_mul W).div_const v
  convert h3 using 1
  simp only [zero_div, Real.cosh_zero, heldRestSq]
  ring

theorem held_shape_is_fixed (W₁ W₂ v h : ℝ) (hW₁ : W₁ ≠ 0) :
    heldPotential W₂ v h = (W₂ / W₁) * heldPotential W₁ v h := by
  unfold heldPotential
  field_simp

theorem held_rest_takes_every_value (v m : ℝ) (hv : v ≠ 0) (hm : 0 < m) :
    ∃ W : ℝ, 0 < W ∧ heldRestSq W v = m ^ 2 := by
  refine ⟨m ^ 2 * v ^ 2, by positivity, ?_⟩
  unfold heldRestSq
  field_simp

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.HeldSelfRead
