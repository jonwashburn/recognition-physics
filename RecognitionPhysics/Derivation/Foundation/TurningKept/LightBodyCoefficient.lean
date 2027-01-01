import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.BodyFour

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

open RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
open RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
open RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
open Filter Topology

noncomputable def lightRatio (z : ℝ) : ℝ := bfq z / (24 * z * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1))

theorem bodyK_over_rest (m : ℝ) (hm : 0 < m) :
    bodyK m = (2 * rate (u0 m)) * lightRatio (Real.sqrt (9 + m) - 2) := by
  obtain ⟨hz1, -, -, hr, -⟩ := bf_u0_z m hm
  rw [bodyK_z m hm, hr]
  unfold lightRatio
  generalize Real.sqrt (9 + m) - 2 = z at *
  have h1 : 0 < z := by linarith
  have hD : 24 * z * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1) ≠ 0 := by positivity
  have hD' : 12 * z * (z + 1) * (z + 2) * (z ^ 2 + 4 * z + 1) ≠ 0 := by positivity
  field_simp
  ring

theorem lightRatio_one : lightRatio 1 = -1 / 72 := by
  unfold lightRatio bfq; norm_num

theorem rest_phase_pos (m : ℝ) (hm : 0 < m) : 0 < 2 * rate (u0 m) := by
  obtain ⟨hz1, -, -, hr, -⟩ := bf_u0_z m hm
  rw [hr]
  have := Real.log_pos hz1
  linarith

theorem light_body_ratio :
    Tendsto (fun m : ℝ => bodyK m / (2 * rate (u0 m))) (𝓝[>] 0) (𝓝 (-1 / 72)) := by
  have hz : Tendsto (fun m : ℝ => Real.sqrt (9 + m) - 2) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun m : ℝ => Real.sqrt (9 + m) - 2) := by fun_prop
    have h0 : Real.sqrt (9 + 0) - 2 = 1 := by
      rw [add_zero, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
    have ht := hc.tendsto 0
    simp only [] at ht
    rwa [h0] at ht
  have hcontR : ContinuousAt lightRatio 1 := by
    unfold lightRatio bfq
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have hlim : Tendsto (fun m : ℝ => lightRatio (Real.sqrt (9 + m) - 2)) (𝓝[>] 0) (𝓝 (-1 / 72)) := by
    rw [← lightRatio_one]
    exact (hcontR.tendsto.comp hz).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  rw [bodyK_over_rest m hm, mul_div_cancel_left₀ _ (rest_phase_pos m hm).ne']

theorem light_body_phase_coefficient :
    Tendsto (fun m : ℝ => bodyK m / (2 * (2 * rate (u0 m)))) (𝓝[>] 0) (𝓝 (-1 / 144)) := by
  have h := light_body_ratio.div_const 2
  refine (h.congr' ?_).trans ?_
  · filter_upwards [self_mem_nhdsWithin] with m hm
    have := (rest_phase_pos m hm).ne'
    field_simp
  · norm_num

end RecognitionPhysics.Derivation.Foundation.TurningKept
