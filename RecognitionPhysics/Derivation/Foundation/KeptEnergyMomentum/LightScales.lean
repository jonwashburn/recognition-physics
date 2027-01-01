import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.LightDir

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

theorem ls_order (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (j : ℕ) (hj : j < 6) :
    Tendsto (fun s : ℝ => (s ^ 2 - (2 * waveRate 0 (fun a => s * n a)) ^ 2) / s ^ j) (𝓝[>] 0) (𝓝 0) := by
  have hp : Tendsto (fun s : ℝ => s ^ (6 - j)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun s : ℝ => s ^ (6 - j)) := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [zero_pow (by omega)] at this
  have L := hp.mul (light_dir n hn)
  rw [zero_mul] at L
  refine L.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : s ≠ 0 := ne_of_gt (Set.mem_Ioi.1 hs)
  have e : s ^ 6 = s ^ (6 - j) * s ^ j := by rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

theorem light_low_orders (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    Tendsto (fun s : ℝ => (s ^ 2 - (2 * waveRate 0 (fun a => s * n a)) ^ 2) / s ^ 3) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s : ℝ => (s ^ 2 - (2 * waveRate 0 (fun a => s * n a)) ^ 2) / s ^ 4) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s : ℝ => (s ^ 2 - (2 * waveRate 0 (fun a => s * n a)) ^ 2) / s ^ 5) (𝓝[>] 0) (𝓝 0) :=
  ⟨ls_order n hn 3 (by norm_num), ls_order n hn 4 (by norm_num), ls_order n hn 5 (by norm_num)⟩

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
