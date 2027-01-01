import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.WilsonSparseProjectionGap

open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem exact_projection_gap
    (E D : Submodule ℝ H) [E.HasOrthogonalProjection]
    (K : H →ₗ[ℝ] V) (L b : ℝ) (hL : 0 < L)
    (hker : ∀ x ∈ E, K x = 0)
    (hupper : ∀ x, ‖K x‖ ^ 2 ≤ L * ‖x‖ ^ 2)
    (hlower : ∀ x ∈ D, b * ‖x‖ ^ 2 ≤ ‖K x‖ ^ 2)
    (w : H) (hw : w ∈ D) :
    ‖E.orthogonalProjectionFn w‖ ^ 2 ≤ (1 - b / L) * ‖w‖ ^ 2 := by
  have hz := hker (E.orthogonalProjectionFn w)
    (E.orthogonalProjectionFn_mem w)
  have heq : K (w - E.orthogonalProjectionFn w) = K w := by
    rw [map_sub, hz, sub_zero]
  have hu := hupper (w - E.orthogonalProjectionFn w)
  rw [heq] at hu
  have hl := hlower w hw
  have hp := E.orthogonalProjectionFn_norm_sq w
  have hc : L * ‖E.orthogonalProjectionFn w‖ ^ 2 ≤ (L - b) * ‖w‖ ^ 2 := by
    nlinarith
  have hc' : ‖E.orthogonalProjectionFn w‖ ^ 2 ≤ ((L - b) * ‖w‖ ^ 2) / L :=
    (le_div_iff₀ hL).mpr (by nlinarith [hc])
  convert hc' using 1 <;> field_simp <;> ring

theorem deleted_projection_gap
    (E D : Submodule ℝ H) [E.HasOrthogonalProjection] [D.HasOrthogonalProjection]
    (q : ℝ) (hq : 0 ≤ q)
    (hgap : ∀ w ∈ D, ‖E.orthogonalProjectionFn w‖ ^ 2 ≤ q * ‖w‖ ^ 2)
    (v : H) (hv : v ∈ E) :
    ‖D.orthogonalProjectionFn v‖ ^ 2 ≤ q * ‖v‖ ^ 2 := by
  let w := D.orthogonalProjectionFn v
  have hinner : ⟪w, v⟫_ℝ = ‖w‖ ^ 2 := by
    have ho := D.orthogonalProjectionFn_inner_eq_zero v w
      (D.orthogonalProjectionFn_mem v)
    rw [inner_sub_left, real_inner_self_eq_norm_sq] at ho
    rw [real_inner_comm]
    linarith
  have heinner : ⟪E.orthogonalProjectionFn w, v⟫_ℝ = ‖w‖ ^ 2 := by
    have ho := E.orthogonalProjectionFn_inner_eq_zero w v hv
    rw [inner_sub_left, hinner] at ho
    linarith
  have hc := real_inner_le_norm (E.orthogonalProjectionFn w) v
  rw [heinner] at hc
  have hsq := (sq_le_sq₀ (sq_nonneg ‖w‖)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hc
  have hg := hgap w (D.orthogonalProjectionFn_mem v)
  have hm := mul_le_mul_of_nonneg_right hg (sq_nonneg ‖v‖)
  by_cases hw : w = 0
  · change ‖w‖ ^ 2 ≤ _
    rw [hw, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    positivity
  · have hn : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
    change ‖w‖ ^ 2 ≤ _
    nlinarith

theorem good_projection_coercivity
    (E D : Submodule ℝ H) [E.HasOrthogonalProjection] [D.HasOrthogonalProjection]
    (K : H →ₗ[ℝ] V) (L b : ℝ) (hL : 0 < L) (hbL : b ≤ L)
    (hker : ∀ x ∈ E, K x = 0)
    (hupper : ∀ x, ‖K x‖ ^ 2 ≤ L * ‖x‖ ^ 2)
    (hlower : ∀ x ∈ D, b * ‖x‖ ^ 2 ≤ ‖K x‖ ^ 2)
    (v : H) (hv : v ∈ E) :
    b / L * ‖v‖ ^ 2 ≤ ‖v - D.orthogonalProjectionFn v‖ ^ 2 := by
  have hq : 0 ≤ 1 - b / L := by
    have := (div_le_one hL).mpr hbL
    linarith
  have hd := deleted_projection_gap E D (1 - b / L) hq
    (exact_projection_gap E D K L b hL hker hupper hlower) v hv
  have hp := D.orthogonalProjectionFn_norm_sq v
  nlinarith

end
end RecognitionPhysics.Derivation.Foundation.WilsonSparseProjectionGap
