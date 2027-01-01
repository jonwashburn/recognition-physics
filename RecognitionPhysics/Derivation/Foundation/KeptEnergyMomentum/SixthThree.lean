import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.FaceOrder

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

theorem sixth_three :
    Tendsto (fun κ : ℝ => (κ ^ 2 - (2 * waveRate 0 ![κ, 0, 0]) ^ 2) / κ ^ 6) (𝓝[>] 0)
        (𝓝 ((1 - ((1 : ℝ) ^ 6 + 0 ^ 6 + 0 ^ 6)) / 60)) ∧
      Tendsto (fun s : ℝ => ((Real.sqrt 2 * s) ^ 2 - (2 * waveRate 0 ![s, s, 0]) ^ 2) / (Real.sqrt 2 * s) ^ 6) (𝓝[>] 0)
        (𝓝 ((1 - ((1 / Real.sqrt 2) ^ 6 + (1 / Real.sqrt 2) ^ 6 + 0 ^ 6)) / 60)) ∧
      Tendsto (fun s : ℝ => ((Real.sqrt 3 * s) ^ 2 - (2 * waveRate 0 ![s, s, s]) ^ 2) / (Real.sqrt 3 * s) ^ 6) (𝓝[>] 0)
        (𝓝 ((1 - ((1 / Real.sqrt 3) ^ 6 + (1 / Real.sqrt 3) ^ 6 + (1 / Real.sqrt 3) ^ 6)) / 60)) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e2 : (1 / Real.sqrt 2) ^ 6 = 1 / 8 := by
    rw [show (1 / Real.sqrt 2) ^ 6 = ((1 / Real.sqrt 2) ^ 2) ^ 3 by ring, div_pow, one_pow, h2]
    norm_num
  have e3 : (1 / Real.sqrt 3) ^ 6 = 1 / 27 := by
    rw [show (1 / Real.sqrt 3) ^ 6 = ((1 / Real.sqrt 3) ^ 2) ^ 3 by ring, div_pow, one_pow, h3]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hk2 : Tendsto (fun κ : ℝ => κ ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h : Continuous (fun κ : ℝ => κ ^ 2) := by fun_prop
      have := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0 : ℝ)) (h.tendsto 0)
      simpa using this
    have L := axis_order.mul hk2
    have ev : (5 / 36288 : ℝ) * 0 = (1 - ((1 : ℝ) ^ 6 + 0 ^ 6 + 0 ^ 6)) / 60 := by norm_num
    rw [ev] at L
    refine L.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    have hk : κ ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hκ)
    field_simp
  · have L := face_order.div_const 8
    have ev : (1 / 10 : ℝ) / 8 = (1 - ((1 / Real.sqrt 2) ^ 6 + (1 / Real.sqrt 2) ^ 6 + 0 ^ 6)) / 60 := by
      rw [e2]; norm_num
    rw [ev] at L
    refine L.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
    have p2 : (Real.sqrt 2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, h2]
    have p6 : (Real.sqrt 2 * s) ^ 6 = 8 * s ^ 6 := by
      rw [show (Real.sqrt 2 * s) ^ 6 = ((Real.sqrt 2 * s) ^ 2) ^ 3 by ring, p2]
      ring
    rw [p2, p6]
    field_simp
  · have L := diag_order.div_const 27
    have ev : (2 / 5 : ℝ) / 27 =
        (1 - ((1 / Real.sqrt 3) ^ 6 + (1 / Real.sqrt 3) ^ 6 + (1 / Real.sqrt 3) ^ 6)) / 60 := by
      rw [e3]; norm_num
    rw [ev] at L
    refine L.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
    have p2 : (Real.sqrt 3 * s) ^ 2 = 3 * s ^ 2 := by rw [mul_pow, h3]
    have p6 : (Real.sqrt 3 * s) ^ 6 = 27 * s ^ 6 := by
      rw [show (Real.sqrt 3 * s) ^ 6 = ((Real.sqrt 3 * s) ^ 2) ^ 3 by ring, p2]
      ring
    rw [p2, p6]
    field_simp

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
