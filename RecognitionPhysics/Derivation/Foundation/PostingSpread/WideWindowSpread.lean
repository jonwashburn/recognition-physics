import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.OneCellRunSpread

/-!
# A walk starting at the central site

With time fixed, the window grows. The formula for the limiting width
depends on both the hopping coefficient and the nonzero action scale.
-/

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open Filter Topology

def centre (m : ℕ) : Fin (2 * m + 1) := ⟨m, by omega⟩

noncomputable def endBound (κ ħ T : ℝ) (m : ℕ) : ℝ :=
  (2 * |κ / ħ| * T) ^ m / m.factorial * Real.exp (2 * |κ / ħ| * T)

theorem place_centre (m : ℕ) : place (centre m) = m := rfl

theorem cellDist_zero_centre (m : ℕ) : cellDist (0 : Fin (2 * m + 1)) (centre m) = m := by
  unfold cellDist centre
  have : (((0 : Fin (2 * m + 1)) : ℕ) : ℤ) - ((m : ℕ) : ℤ) = -((m : ℕ) : ℤ) := by simp
  rw [this, Int.natAbs_neg]
  simp

theorem cellDist_last_centre (m : ℕ) : cellDist (Fin.last (2 * m)) (centre m) = m := by
  unfold cellDist centre
  have : (((Fin.last (2 * m)) : ℕ) : ℤ) - ((m : ℕ) : ℤ) = ((m : ℕ) : ℤ) := by
    simp only [Fin.val_last]; push_cast; ring
  rw [this]
  simp

theorem endBound_nonneg {κ ħ T : ℝ} (hT : 0 ≤ T) (m : ℕ) : 0 ≤ endBound κ ħ T m := by
  unfold endBound; positivity

theorem far_le_endBound {κ ħ T s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (m : ℕ) :
    (2 * |κ / ħ| * |s|) ^ m / m.factorial * Real.exp (2 * |κ / ħ| * |s|) ≤ endBound κ ħ T m := by
  unfold endBound
  have hs0 : |s| = s := abs_of_nonneg hs.1
  rw [hs0]
  have ha : 0 ≤ 2 * |κ / ħ| := by positivity
  have h1 : 2 * |κ / ħ| * s ≤ 2 * |κ / ħ| * T := mul_le_mul_of_nonneg_left hs.2 ha
  have h0 : 0 ≤ 2 * |κ / ħ| * s := mul_nonneg ha hs.1
  apply mul_le_mul _ (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
    (div_nonneg (pow_nonneg (h0.trans h1) m) (by positivity))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h1 m) (by positivity)

theorem centre_end_le (κ ħ : ℝ) {T : ℝ} (m : ℕ) :
    ∀ s ∈ Set.Icc (0 : ℝ) T, ‖hopRun κ ħ (centre m) s 0‖ ≤ endBound κ ħ T m ∧
      ‖hopRun κ ħ (centre m) s (Fin.last (2 * m))‖ ≤ endBound κ ħ T m := by
  intro s hs
  constructor
  · have h := hopRun_far_le κ ħ s (centre m) 0
    rw [cellDist_zero_centre] at h
    exact h.trans (far_le_endBound hs m)
  · have h := hopRun_far_le κ ħ s (centre m) (Fin.last (2 * m))
    rw [cellDist_last_centre] at h
    exact h.trans (far_le_endBound hs m)

theorem endBound_tendsto (κ ħ T : ℝ) : Tendsto (endBound κ ħ T) atTop (𝓝 0) := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop (2 * |κ / ħ| * T)).mul_const
    (Real.exp (2 * |κ / ħ| * T))
  rw [zero_mul] at h
  exact h

theorem cell_endBound_tendsto (κ ħ T : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) * endBound κ ħ T m) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := (endBound_tendsto κ ħ T).const_mul (2 * |κ / ħ| * T)
  rw [mul_zero] at h
  refine h.congr (fun m => ?_)
  unfold endBound
  rw [Nat.factorial_succ]
  push_cast
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

noncomputable def wideError (κ ħ T : ℝ) (m : ℕ) : ℝ :=
  (16 * (2 * κ ^ 2 / ħ ^ 2) * |κ / ħ| * endBound κ ħ T m * T +
      2 * ((2 * m : ℕ) : ℝ) * (2 * κ ^ 2 / ħ ^ 2) * endBound κ ħ T m ^ 2) * T * T +
    (2 * κ ^ 2 / ħ ^ 2 * endBound κ ħ T m * T * T) *
      (2 * place (centre m) + 2 * κ ^ 2 / ħ ^ 2 * endBound κ ħ T m * T * T)

theorem wideError_tendsto (κ ħ T : ℝ) : Tendsto (wideError κ ħ T) atTop (𝓝 0) := by
  set k := 2 * κ ^ 2 / ħ ^ 2
  have hη := endBound_tendsto κ ħ T
  have hmη := cell_endBound_tendsto κ ħ T
  have hsum := (((hη.const_mul (16 * k * |κ / ħ| * T * T * T)).add
      ((hmη.mul hη).const_mul (4 * k * T * T))).add (hmη.const_mul (2 * k * T * T))).add
      ((hη.mul hη).const_mul (k * T * T * k * T * T))
  simp only [mul_zero, add_zero] at hsum
  refine hsum.congr (fun m => ?_)
  unfold wideError
  rw [place_centre]
  push_cast
  ring

theorem one_cell_run_spreads {κ ħ T : ℝ} (hħ : ħ ≠ 0) (hT : 0 ≤ T) :
    Tendsto (fun m : ℕ => placeSpread (hopRun κ ħ (centre m) T)) atTop (𝓝 (2 * κ ^ 2 * T ^ 2 / ħ ^ 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ (wideError_tendsto κ ħ T)
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_eq_abs]
  have hc0 : 0 < ((centre m : Fin (2 * m + 1)) : ℕ) := by show 0 < m; omega
  have hcn : ((centre m : Fin (2 * m + 1)) : ℕ) < 2 * m := by show m < 2 * m; omega
  exact run_spread_near hħ hT (endBound_nonneg hT m) (centre m) hc0 hcn (centre_end_le κ ħ m)

theorem one_cell_run_width {κ ħ T : ℝ} (hħ : ħ ≠ 0) (hT : 0 ≤ T) :
    Tendsto (fun m : ℕ => Real.sqrt (placeSpread (hopRun κ ħ (centre m) T))) atTop
      (𝓝 (Real.sqrt 2 * |κ| * T / |ħ|)) := by
  have h := (one_cell_run_spreads (κ := κ) hħ hT).sqrt
  have he : Real.sqrt (2 * κ ^ 2 * T ^ 2 / ħ ^ 2) = Real.sqrt 2 * |κ| * T / |ħ| := by
    rw [Real.sqrt_div' _ (sq_nonneg ħ), Real.sqrt_sq_eq_abs, Real.sqrt_mul' _ (sq_nonneg T),
      Real.sqrt_sq hT, Real.sqrt_mul' _ (sq_nonneg κ), Real.sqrt_sq_eq_abs]
  rwa [he] at h

end RecognitionPhysics.Derivation.Foundation.PostingSpread
