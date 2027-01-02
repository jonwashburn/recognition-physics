import RecognitionPhysics.Derivation.Foundation.MidpointCalibration
import RecognitionPhysics.Derivation.Foundation.GoldenVisibility

/-! A downward deviation at a single irrational point shows that the
factor two in the midpoint allowance is optimal, even for one calibration. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.MidpointReporting

open RecognitionPhysics.Foundation.NativeReporting CountBrackets OrderedCost LiteralCalibration
open CalibrationBand SharedCalibration

open RecognitionPhysics.Foundation.GoldenScaling (φ phi_gt_one)

def dip (κ ε δ x : ℝ) : ℝ :=
  affineCost (2 / κ) (-ε) x - if x = φ then 2 * δ else 0

theorem dip_le (κ ε : ℝ) {δ : ℝ} (hd : 0 ≤ δ) (x : ℝ) :
    dip κ ε δ x ≤ affineCost (2 / κ) (-ε) x := by
  unfold dip
  split <;> linarith

theorem dip_at_phi (κ ε δ : ℝ) : dip κ ε δ φ = 2 / κ * Jcost φ - ε - 2 * δ := by
  simp only [dip, if_true, affineCost, sub_eq_add_neg]

theorem dip_cap (κ ε : ℝ) {δ : ℝ} (hd : 0 ≤ δ) : BoundedAtBalance (dip κ ε δ) :=
  affine_cap _ _ (fun x _ => dip_le κ ε hd x)

theorem dip_counts {κ ε : ℝ} (hk : 0 < κ) (he : 0 ≤ ε) (δ : ℝ) :
    Within (dip κ ε δ) κ ε := by
  intro a b ha hb
  have hh : Irrational φ := Real.goldenRatio_irrational
  have hn : (a : ℝ) / b ≠ φ := by
    intro h
    apply hh.ne_rational (a : ℤ) (b : ℤ)
    simpa only [Int.cast_natCast] using h.symm
  rw [dip, if_neg hn, reading_eq hk (by exact_mod_cast ha) (by exact_mod_cast hb),
    affineCost, sub_zero, add_sub_cancel_left, abs_neg, abs_of_nonneg he]

theorem dip_midpoint {κ δ : ℝ} (hk : 0 < κ) (hd : 0 ≤ δ) (ε : ℝ) :
    Midpoint (dip κ ε δ) δ := by
  intro u v
  have h := affine_midpoint (show 0 ≤ 2 / κ by positivity) (-ε) u v
  have hl := dip_le κ ε hd (Real.exp ((u + v) / 2))
  by_cases hu : Real.exp u = φ
  · by_cases hv : Real.exp v = φ
    · have he := Real.exp_injective (hu.trans hv.symm)
      subst v
      rw [show (u + u) / 2 = u by ring]
      linarith
    · unfold dip at hl ⊢
      rw [if_pos hu, if_neg hv]
      linarith
  · unfold dip at hl ⊢
    rw [if_neg hu]
    by_cases hv : Real.exp v = φ
    · rw [if_pos hv]
      linarith
    · rw [if_neg hv]
      linarith

theorem sharp_uniform {κ ε δ t : ℝ} (hk : 0 < κ) (he : 0 ≤ ε) (hd : 0 ≤ δ) :
    (∀ F, Within F κ ε → Midpoint F δ → BoundedAtBalance F → FitsGain F t (2 / κ)) ↔
      ε + 2 * δ ≤ t := by
  constructor
  · intro h
    have hh := h _ (dip_counts hk he δ) (dip_midpoint hk hd ε) (dip_cap κ ε hd) φ
      (zero_lt_one.trans phi_gt_one)
    rw [dip_at_phi] at hh
    linarith [(abs_le.mp hh).1]
  · intro h F hf hm hb x hx
    exact (common_recovery hk he hf hm hb x hx).trans h

end RecognitionPhysics.Derivation.Foundation.MidpointReporting

end
