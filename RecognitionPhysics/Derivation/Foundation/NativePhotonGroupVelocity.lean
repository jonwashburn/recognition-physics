import RecognitionPhysics.Derivation.Foundation.NativePhotonDispersion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGroupVelocity

open NativePhotonDispersion
open scoped BigOperators
noncomputable section

def velocity (CE : ℝ) (k : Momentum) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun j =>
    CE / (Real.sqrt (latticeSymbol k) *
      Real.sqrt (1 + (Real.sqrt (latticeSymbol k) / 2) ^ 2)) * Real.sin (k j))

def differential (CE : ℝ) (k : Momentum) : Momentum →L[ℝ] ℝ :=
  ∑ j, velocity CE k j • ContinuousLinearMap.proj j

lemma hasFDerivAt_latticeSymbol (k : Momentum) :
    HasFDerivAt latticeSymbol
      ((2 : ℝ) • ∑ j, Real.sin (k j) •
        (ContinuousLinearMap.proj j : Momentum →L[ℝ] ℝ)) k := by
  have h := (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    ((hasFDerivAt_apply (𝕜 := ℝ) j k).cos.const_sub 1))).const_mul 2
  convert h using 1
  ext v
  simp

theorem hasFDerivAt_frequency (CE : ℝ) (k : Momentum)
    (hk : 0 < latticeSymbol k) :
    HasFDerivAt (frequency CE) (differential CE k) k := by
  have hroot := (hasFDerivAt_latticeSymbol k).sqrt (ne_of_gt hk)
  have hhalf := hroot.const_mul (1 / 2 : ℝ)
  have h := hhalf.arsinh
  have hh := h.const_mul (2 * CE)
  convert hh using 1
  · funext q
    simp [frequency, div_eq_mul_inv, mul_comm]
  · ext v
    simp [differential, velocity, ContinuousLinearMap.sum_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [inv_mul_eq_div]
    ring

theorem fderiv_frequency_apply (CE : ℝ) (k v : Momentum)
    (hk : 0 < latticeSymbol k) :
    fderiv ℝ (frequency CE) k v = ∑ j, velocity CE k j * v j := by
  rw [(hasFDerivAt_frequency CE k hk).fderiv]
  simp [differential]

lemma sum_sin_sq_le_latticeSymbol (k : Momentum) :
    (∑ j, Real.sin (k j) ^ 2) ≤ latticeSymbol k := by
  unfold latticeSymbol
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  nlinarith [Real.sin_sq_add_cos_sq (k j), sq_nonneg (1 - Real.cos (k j))]

theorem norm_velocity_sq_le (CE : ℝ) (k : Momentum) :
    ‖velocity CE k‖ ^ 2 ≤
      CE ^ 2 / (1 + (Real.sqrt (latticeSymbol k) / 2) ^ 2) := by
  let s := latticeSymbol k
  have hs : 0 ≤ s := latticeSymbol_nonneg k
  have hr : (Real.sqrt s) ^ 2 = s := Real.sq_sqrt hs
  have ha : 0 < 1 + (Real.sqrt s / 2) ^ 2 := by positivity
  have ht : (Real.sqrt (1 + (Real.sqrt s / 2) ^ 2)) ^ 2 =
      1 + (Real.sqrt s / 2) ^ 2 := Real.sq_sqrt (le_of_lt ha)
  rw [EuclideanSpace.norm_sq_eq]
  simp only [velocity, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [← Finset.mul_sum]
  change (CE / (Real.sqrt s * Real.sqrt (1 + (Real.sqrt s / 2) ^ 2))) ^ 2 *
    (∑ j, Real.sin (k j) ^ 2) ≤ _
  calc
    _ ≤ (CE / (Real.sqrt s * Real.sqrt (1 + (Real.sqrt s / 2) ^ 2))) ^ 2 * s :=
      mul_le_mul_of_nonneg_left (sum_sin_sq_le_latticeSymbol k) (sq_nonneg _)
    _ ≤ CE ^ 2 / (1 + (Real.sqrt s / 2) ^ 2) := by
      by_cases hz : s = 0
      · simp [hz, sq_nonneg]
      · have hrn : Real.sqrt s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (lt_of_le_of_ne hs (Ne.symm hz)))
        have htn : Real.sqrt (1 + (Real.sqrt s / 2) ^ 2) ≠ 0 :=
          ne_of_gt (Real.sqrt_pos.mpr ha)
        apply le_of_eq
        rw [div_pow, mul_pow, hr, ht]
        field_simp

theorem norm_velocity_le {CE : ℝ} (hCE : 0 ≤ CE) (k : Momentum) :
    ‖velocity CE k‖ ≤ CE := by
  have h := norm_velocity_sq_le CE k
  have ha : 1 ≤ 1 + (Real.sqrt (latticeSymbol k) / 2) ^ 2 := by nlinarith [sq_nonneg (Real.sqrt (latticeSymbol k) / 2)]
  have hb : CE ^ 2 / (1 + (Real.sqrt (latticeSymbol k) / 2) ^ 2) ≤ CE ^ 2 :=
    div_le_self (sq_nonneg _) ha
  nlinarith [norm_nonneg (velocity CE k)]

theorem norm_velocity_sq_le_symbol (CE : ℝ) (k : Momentum) :
    ‖velocity CE k‖ ^ 2 ≤ CE ^ 2 / (1 + latticeSymbol k / 4) := by
  simpa [div_pow, Real.sq_sqrt (latticeSymbol_nonneg k), show (2 : ℝ) ^ 2 = 4 by norm_num] using
    norm_velocity_sq_le CE k

theorem norm_velocity_lt {CE : ℝ} (hCE : 0 < CE) (k : Momentum)
    (hk : 0 < latticeSymbol k) : ‖velocity CE k‖ < CE := by
  have h := norm_velocity_sq_le_symbol CE k
  have ha : 1 < 1 + latticeSymbol k / 4 := by linarith
  have hb := div_lt_self (sq_pos_of_pos hCE) ha
  nlinarith [norm_nonneg (velocity CE k)]

def axialMomentum (t : ℝ) : Momentum := ![2 * t, 0, 0]

lemma latticeSymbol_axial (t : ℝ) :
    latticeSymbol (axialMomentum t) = (2 * Real.sin t) ^ 2 := by
  simp [latticeSymbol, axialMomentum, Fin.sum_univ_succ, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq t]

lemma velocity_axial_component (CE t : ℝ) (ht : 0 < t) (htp : t < Real.pi) :
    velocity CE (axialMomentum t) 0 =
      CE * Real.cos t / Real.sqrt (1 + Real.sin t ^ 2) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi ht htp
  have hr : Real.sqrt (latticeSymbol (axialMomentum t)) = 2 * Real.sin t := by
    rw [latticeSymbol_axial, Real.sqrt_sq (by positivity)]
  change CE / (Real.sqrt (latticeSymbol (axialMomentum t)) *
    Real.sqrt (1 + (Real.sqrt (latticeSymbol (axialMomentum t)) / 2) ^ 2)) *
      Real.sin (2 * t) = _
  rw [hr, Real.sin_two_mul]
  have hcancel : 2 * Real.sin t / 2 = Real.sin t := by ring
  rw [hcancel]
  have hz : Real.sqrt (1 + Real.sin t ^ 2) ≠ 0 := by positivity
  field_simp [ne_of_gt hs, hz]

theorem tendsto_axial_velocity_component (CE : ℝ) :
    Filter.Tendsto (fun t => velocity CE (axialMomentum t) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds CE) := by
  have hc : ContinuousAt
      (fun t : ℝ => CE * Real.cos t / Real.sqrt (1 + Real.sin t ^ 2)) 0 := by
    exact (continuousAt_const.mul Real.continuous_cos.continuousAt).div
      (Real.continuous_sqrt.continuousAt.comp
        (continuousAt_const.add (Real.continuous_sin.continuousAt.pow 2))) (by simp)
  have he : (fun t => velocity CE (axialMomentum t) 0) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun t : ℝ => CE * Real.cos t / Real.sqrt (1 + Real.sin t ^ 2)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (gt_mem_nhds Real.pi_pos)] with t ht htp
    exact velocity_axial_component CE t ht htp
  have hc' := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [Real.cos_zero, Real.sin_zero, zero_pow (by norm_num : 2 ≠ 0),
    add_zero, Real.sqrt_one, mul_one, div_one] at hc'
  exact hc'.congr' he.symm

theorem tendsto_axial_speed {CE : ℝ} (hCE : 0 ≤ CE) :
    Filter.Tendsto (fun t => ‖velocity CE (axialMomentum t)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds CE) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_axial_velocity_component CE) tendsto_const_nhds
  · intro t
    exact (le_abs_self _).trans (PiLp.norm_apply_le (velocity CE (axialMomentum t)) 0)
  · intro t
    exact norm_velocity_le hCE _

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonGroupVelocity
