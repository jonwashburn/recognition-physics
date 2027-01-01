import RecognitionPhysics.Derivation.Constants.AnchorIndependence

namespace RecognitionPhysics.Derivation.Constants.AnchorUncertainty

open Dimensions RSNativeUnits CalibrationInvariants AnchorIndependence

noncomputable section

def logChange (d : Dimension) (a b : ExternalCalibration) : ℝ :=
  Real.log (factor d b) - Real.log (factor d a)

theorem logChange_ratio (d : Dimension) (a b : ExternalCalibration) :
    logChange d a b = Real.log (factor d b / factor d a) :=
  (Real.log_div (factor_pos _ _).ne.symm (factor_pos _ _).ne.symm).symm

def firstWeight (d e f : Dimension) : ℝ := (determinant f e : ℝ) / determinant d e

def secondWeight (d e f : Dimension) : ℝ := (determinant d f : ℝ) / determinant d e

theorem change_formula {d e : Dimension} (h : determinant d e ≠ 0) (f : Dimension)
    (a b : ExternalCalibration) :
    logChange f a b = firstWeight d e f * logChange d a b +
      secondWeight d e f * logChange e a b := by
  have hn : (determinant d e : ℝ) ≠ 0 := by exact_mod_cast h
  simp only [logChange, firstWeight, secondWeight, log_factor]
  field_simp
  simp only [real_determinant]
  ring

theorem prescribe_changes {d e : Dimension} (h : determinant d e ≠ 0)
    (a : ExternalCalibration) (x y : ℝ) :
    ∃ b, logChange d a b = x ∧ logChange e a b = y := by
  obtain ⟨b, ⟨hd, he⟩, _⟩ := unique_positive_readings h
    (Real.exp_pos (x + Real.log (factor d a))) (Real.exp_pos (y + Real.log (factor e a)))
  exact ⟨b, by simp [logChange, hd, he]⟩

theorem unbounded_with_one_anchor {d f : Dimension} (h : determinant d f ≠ 0)
    (a : ExternalCalibration) (B : ℝ) :
    ∃ b, factor d b = factor d a ∧ B < |logChange f a b| := by
  obtain ⟨b, h1, h2⟩ := prescribe_changes h a 0 (B + 1)
  refine ⟨b, positive_log_eq (factor_pos _ _) (factor_pos _ _) (sub_eq_zero.mp h1), ?_⟩
  rw [h2]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

def radius (d e f : Dimension) (ε η : ℝ) : ℝ :=
  |firstWeight d e f| * ε + |secondWeight d e f| * η

theorem change_bound {d e : Dimension} (h : determinant d e ≠ 0) (f : Dimension)
    {a b : ExternalCalibration} {ε η : ℝ}
    (hd : |logChange d a b| ≤ ε) (he : |logChange e a b| ≤ η) :
    |logChange f a b| ≤ radius d e f ε η := by
  rw [change_formula h f a b]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hd (abs_nonneg _))
    (mul_le_mul_of_nonneg_left he (abs_nonneg _))

theorem signed_endpoint (k : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    ∃ x, |x| ≤ r ∧ k * x = |k| * r := by
  rcases le_total 0 k with hk | hk
  · exact ⟨r, by simp [abs_of_nonneg hr, abs_of_nonneg hk]⟩
  · exact ⟨-r, by simp [abs_of_nonneg hr, abs_of_nonpos hk]⟩

theorem sharp_bound {d e : Dimension} (h : determinant d e ≠ 0)
    (f : Dimension) (a : ExternalCalibration) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    IsGreatest {z : ℝ | ∃ b, |logChange d a b| ≤ ε ∧ |logChange e a b| ≤ η ∧
      z = |logChange f a b|} (radius d e f ε η) := by
  constructor
  · obtain ⟨x, hx, h1⟩ := signed_endpoint (firstWeight d e f) hε
    obtain ⟨y, hy, h2⟩ := signed_endpoint (secondWeight d e f) hη
    obtain ⟨b, hd, he⟩ := prescribe_changes h a x y
    refine ⟨b, hd.symm ▸ hx, he.symm ▸ hy, ?_⟩
    rw [change_formula h f a b, hd, he, h1, h2, abs_of_nonneg (by positivity)]
    rfl
  · rintro z ⟨b, hd, he, rfl⟩
    exact change_bound h f hd he

theorem time_radius (ε η : ℝ) : radius dim_hbar dim_G dim_T ε η = (ε + η) / 2 := by
  norm_num [radius, firstWeight, secondWeight, determinant, dim_hbar, dim_G, dim_T]
  ring

theorem sharp_time_bound (a : ExternalCalibration) {ε η : ℝ} (hε : 0 ≤ ε) (hη : 0 ≤ η) :
    IsGreatest {z : ℝ | ∃ b, |logChange dim_hbar a b| ≤ ε ∧ |logChange dim_G a b| ≤ η ∧
      z = |logChange dim_T a b|} ((ε + η) / 2) := by
  rw [← time_radius]
  exact sharp_bound (by decide : determinant dim_hbar dim_G ≠ 0) dim_T a hε hη

end

end RecognitionPhysics.Derivation.Constants.AnchorUncertainty
