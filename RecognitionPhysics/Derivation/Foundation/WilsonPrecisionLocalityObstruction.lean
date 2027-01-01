import RecognitionPhysics.Derivation.Foundation.WilsonCompressedPrecision

namespace RecognitionPhysics.Derivation.Foundation.WilsonPrecisionLocalityObstruction

open RecognitionPhysics.Derivation.Foundation.WilsonCompressedPrecision
open scoped InnerProductSpace BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (E : Submodule ℝ (EuclideanSpace ℝ ι))

def disjointCoordinates (b c : E) : Prop :=
  ∀ i, (b : EuclideanSpace ℝ ι) i = 0 ∨ (c : EuclideanSpace ℝ ι) i = 0

theorem compressed_cross_eq_zero (t : ι → ℝ) (b c : E)
    (hbc : disjointCoordinates E b c) :
    ⟪b, compressedPrecision E t c⟫_ℝ = 0 := by
  rw [compressedPrecision_hform]
  apply Finset.sum_eq_zero
  intro i _
  rcases hbc i with hb | hc
  · simp [hb]
  · simp [hc]

omit [DecidableEq ι] in
theorem disjoint_inner_eq_zero (b c : E) (hbc : disjointCoordinates E b c) :
    ⟪b, c⟫_ℝ = 0 := by
  change ⟪(b : EuclideanSpace ℝ ι), (c : EuclideanSpace ℝ ι)⟫_ℝ = 0
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  rcases hbc i with hb | hc
  · simp [hb]
  · simp [hc]

def surrogatePrecision (u : E) : E →L[ℝ] E :=
  (1 / 2 : ℝ) • 1 - (1 / 4 : ℝ) • (innerSL ℝ u).smulRight u

omit [DecidableEq ι] in
theorem surrogate_cross (u b c : E) (hbc : disjointCoordinates E b c) :
    ⟪b, surrogatePrecision E u c⟫_ℝ =
      -(1 / 4 : ℝ) * ⟪u, c⟫_ℝ * ⟪b, u⟫_ℝ := by
  simp [surrogatePrecision, inner_sub_right, inner_smul_right,
    disjoint_inner_eq_zero E b c hbc]
  ring

omit [DecidableEq ι] in

theorem surrogate_cross_one_sixteenth (u b c : E)
    (hbc : disjointCoordinates E b c)
    (hbu : ⟪b, u⟫_ℝ = 1 / 2) (huc : ⟪u, c⟫_ℝ = 1 / 2) :
    ⟪b, surrogatePrecision E u c⟫_ℝ = -(1 / 16 : ℝ) := by
  rw [surrogate_cross E u b c hbc, hbu, huc]
  norm_num

theorem surrogate_not_diagonal (u b c : E)
    (hbc : disjointCoordinates E b c)
    (hbu : ⟪b, u⟫_ℝ = 1 / 2) (huc : ⟪u, c⟫_ℝ = 1 / 2)
    (t : ι → ℝ) :
    surrogatePrecision E u ≠ (compressedPrecision E t).toContinuousLinearMap := by
  intro heq
  have h := surrogate_cross_one_sixteenth E u b c hbc hbu huc
  rw [heq] at h
  change ⟪b, compressedPrecision E t c⟫_ℝ = -(1 / 16 : ℝ) at h
  rw [compressed_cross_eq_zero E t b c hbc] at h
  norm_num at h

theorem surrogate_distance_ge_one_sixteenth (u b c : E)
    (hbc : disjointCoordinates E b c)
    (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hbu : ⟪b, u⟫_ℝ = 1 / 2) (huc : ⟪u, c⟫_ℝ = 1 / 2)
    (t : ι → ℝ) :
    (1 / 16 : ℝ) ≤
      ‖surrogatePrecision E u - (compressedPrecision E t).toContinuousLinearMap‖ := by
  let D := surrogatePrecision E u - (compressedPrecision E t).toContinuousLinearMap
  have hcross : ⟪b, D c⟫_ℝ = -(1 / 16 : ℝ) := by
    change ⟪b, surrogatePrecision E u c - compressedPrecision E t c⟫_ℝ = _
    rw [inner_sub_right, surrogate_cross_one_sixteenth E u b c hbc hbu huc,
      compressed_cross_eq_zero E t b c hbc, sub_zero]
  have hbound : ‖⟪b, D c⟫_ℝ‖ ≤ ‖b‖ * ‖D c‖ := norm_inner_le_norm b (D c)
  rw [hcross, hb, one_mul] at hbound
  have hD := D.le_opNorm c
  rw [hc, mul_one] at hD
  norm_num at hbound
  exact hbound.trans hD

end
end RecognitionPhysics.Derivation.Foundation.WilsonPrecisionLocalityObstruction
