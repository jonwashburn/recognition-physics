import RecognitionPhysics.Derivation.Foundation.InvisibleLogDirection
import RecognitionPhysics.Derivation.Foundation.SharpMidpointError

/-! Both hypotheses of the midpoint criterion are consequential.
A bounded invisible change also attains the upper error allowance. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

open RecognitionPhysics.Foundation.GoldenScaling (φ phi_gt_one)

theorem cap_essential :
    ∃ F, ReportsNativeLinear F 2 ∧ Midpoint F 0 ∧
      (∀ x, 0 < x → 0 ≤ F x) ∧ (∀ x, F x⁻¹ = F x) ∧
      (∃ x, 0 < x ∧ Jcost x < F x) ∧ ¬ BoundedAtBalance F := by
  obtain ⟨A, ha, hz⟩ := invisible_functional
  have hh := hidden_exact hz
  have hm := hidden_midpoint A
  refine ⟨hiddenReport A, hh, hm, fun x hx =>
    add_nonneg (cost_nonneg hx) (abs_nonneg _), hidden_symmetric A, hidden_differs ha, ?_⟩
  intro hb
  obtain ⟨x, hx, hlt⟩ := hidden_differs ha
  have he := (exact_iff (by norm_num : (0 : ℝ) < 2) hh).mpr ⟨hm, hb⟩ x hx
  norm_num at he
  exact hlt.ne he.symm

theorem midpoint_essential :
    ∃ F, ReportsNativeLinear F 2 ∧ BoundedAtBalance F ∧
      (∀ x, 0 < x → 0 ≤ F x) ∧ F φ = 0 ∧ ¬ Midpoint F 0 := by
  have hp : 0 < Jcost φ := (cost_pos_iff (zero_lt_one.trans phi_gt_one)).mpr
    (ne_of_gt phi_gt_one)
  let d := Jcost φ / 2
  have hd : 0 ≤ d := (half_pos hp).le
  have hh := (zero_error _ _).mp (dip_counts (by norm_num : (0 : ℝ) < 2) le_rfl d)
  have hb := dip_cap 2 0 hd
  have hf : dip 2 0 d φ = 0 := by rw [dip_at_phi]; unfold d; ring
  refine ⟨_, hh, hb, ?_, hf, ?_⟩
  · intro x hx
    by_cases he : x = φ
    · rw [he, hf]
    · rw [dip, if_neg he, affineCost]
      linarith [cost_nonneg hx]
  · intro hm
    have he := (exact_iff (by norm_num : (0 : ℝ) < 2) hh).mpr ⟨hm, hb⟩ φ
      (zero_lt_one.trans phi_gt_one)
    linarith

def lifted (A : ℝ →ₗ[ℚ] ℚ) (κ ε δ x : ℝ) : ℝ :=
  affineCost (2 / κ) ε x + if A (Real.log x) = 0 then 0 else 2 * δ

theorem lifted_midpoint (A : ℝ →ₗ[ℚ] ℚ) {κ δ : ℝ} (hk : 0 < κ) (hd : 0 ≤ δ)
    (ε : ℝ) : Midpoint (lifted A κ ε δ) δ := by
  intro u v
  have h := affine_midpoint (show 0 ≤ 2 / κ by positivity) ε u v
  simp only [lifted, Real.log_exp]
  by_cases hu : A u = 0
  · rw [if_pos hu]
    by_cases hv : A v = 0
    · have hh := map_add A ((u + v) / 2) ((u + v) / 2)
      rw [show (u + v) / 2 + (u + v) / 2 = u + v by ring, map_add, hu, hv] at hh
      rw [if_pos hv, if_pos (show A ((u + v) / 2) = 0 by linarith)]
      linarith
    · rw [if_neg hv]
      split <;> linarith
  · rw [if_neg hu]
    split <;> split <;> linarith

theorem sharp_upper {κ ε δ : ℝ} (hk : 0 < κ) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    ∃ F, Within F κ ε ∧ Midpoint F δ ∧ BoundedAtBalance F ∧
      ∃ x, 0 < x ∧ F x = 2 / κ * Jcost x + ε + 2 * δ := by
  obtain ⟨A, ha, hz⟩ := invisible_functional
  refine ⟨lifted A κ ε δ, ?_, lifted_midpoint A hk hd ε, ?_, ?_⟩
  · intro a b h₁ h₂
    have hh := hz ((a : ℚ) / b)
    push_cast at hh
    rw [lifted, if_pos hh, add_zero, reading_eq hk (by exact_mod_cast h₁)
      (by exact_mod_cast h₂), affineCost, add_sub_cancel_left, abs_of_nonneg he]
  · apply affine_cap (2 / κ) (ε + 2 * δ)
    intro x _
    unfold lifted affineCost
    split <;> linarith
  · obtain ⟨u, hu⟩ : ∃ u, A u ≠ 0 := by
      by_contra! h
      exact ha (LinearMap.ext h)
    refine ⟨Real.exp u, Real.exp_pos _, ?_⟩
    rw [lifted, Real.log_exp, if_neg hu, affineCost]

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
