import RecognitionPhysics.Derivation.Foundation.SharedCalibration

/-! Geometric midpoint reports with an additive tolerance and a local upper bound.
The inequalities concern the raw readings. No continuity of the report is assumed. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

def Midpoint (F : ℝ → ℝ) (δ : ℝ) : Prop :=
  ∀ u v : ℝ, F (Real.exp ((u + v) / 2)) ≤ (F (Real.exp u) + F (Real.exp v)) / 2 + δ

def Cap (F : ℝ → ℝ) (ρ M : ℝ) : Prop :=
  0 < ρ ∧ ∀ u : ℝ, |u| ≤ ρ → F (Real.exp u) ≤ M

def BoundedAtBalance (F : ℝ → ℝ) : Prop := ∃ ρ M, Cap F ρ M

theorem geometric_iff (F : ℝ → ℝ) (δ : ℝ) :
    Midpoint F δ ↔ ∀ x y : ℝ, 0 < x → 0 < y →
      F (Real.sqrt (x * y)) ≤ (F x + F y) / 2 + δ := by
  constructor
  · intro h x y hx hy
    have hh := h (Real.log x) (Real.log y)
    rwa [Real.exp_half, Real.exp_add, Real.exp_log hx, Real.exp_log hy] at hh
  · intro h u v
    rw [Real.exp_half, Real.exp_add]
    exact h _ _ (Real.exp_pos _) (Real.exp_pos _)

theorem exp_midpoint (u v : ℝ) :
    Real.exp ((u + v) / 2) ≤ (Real.exp u + Real.exp v) / 2 := by
  have h := convexOn_exp.2 (Set.mem_univ u) (Set.mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (u + v) / 2 = 1 / 2 * u + 1 / 2 * v by ring]
  linarith

theorem cost_midpoint : Midpoint Jcost 0 := by
  intro u v
  have h := exp_midpoint (-u) (-v)
  rw [show (-u + -v) / 2 = -((u + v) / 2) by ring, Real.exp_neg, Real.exp_neg,
    Real.exp_neg] at h
  unfold Jcost
  linarith [exp_midpoint u v]

theorem affine_midpoint {g : ℝ} (hg : 0 ≤ g) (e : ℝ) :
    Midpoint (affineCost g e) 0 := by
  intro u v
  unfold affineCost
  linarith [mul_le_mul_of_nonneg_left (cost_midpoint u v) hg]

theorem bounded_of_continuous {H F : ℝ → ℝ}
    (hc : ContinuousAt H 1) (hle : ∀ x, 0 < x → F x ≤ H x) : BoundedAtBalance F := by
  have ht : ContinuousAt (fun t => H (Real.exp t)) 0 := by
    apply ContinuousAt.comp (f := Real.exp) _ Real.continuous_exp.continuousAt
    simpa using hc
  obtain ⟨r, hr, hs⟩ := Metric.continuousAt_iff.mp ht 1 one_pos
  refine ⟨r / 2, H 1 + 1, half_pos hr, ?_⟩
  intro u hu
  have hh := hs (show dist u 0 < r by rw [Real.dist_eq, sub_zero]; linarith)
  simp only [Real.dist_eq, Real.exp_zero, abs_lt] at hh
  exact (hle _ (Real.exp_pos u)).trans (by linarith [hh.2])

theorem affine_cap (g e : ℝ) {F : ℝ → ℝ}
    (hle : ∀ x, 0 < x → F x ≤ affineCost g e x) : BoundedAtBalance F :=
  bounded_of_continuous ((affine_continuous g e).continuousAt
    (isOpen_Ioi.mem_nhds (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num))) hle

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
