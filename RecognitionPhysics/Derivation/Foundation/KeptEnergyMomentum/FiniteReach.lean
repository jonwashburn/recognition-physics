import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Real Filter Topology

noncomputable def reachValue (N : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, c n * Real.sin ((n + 1 : ℝ) * x)

theorem reachValue_continuous (N : ℕ) (c : ℕ → ℝ) : Continuous (reachValue N c) := by
  unfold reachValue
  fun_prop

theorem reachValue_at_pi (N : ℕ) (c : ℕ → ℝ) : reachValue N c π = 0 := by
  unfold reachValue
  apply Finset.sum_eq_zero
  intro n _
  have h : Real.sin ((n + 1 : ℝ) * π) = 0 := by
    have := Real.sin_nat_mul_pi (n + 1)
    simpa using this
  rw [h, mul_zero]

theorem finite_reach_misses_the_turn (N : ℕ) (c : ℕ → ℝ) :
    ¬ ∀ x ∈ Set.Ioo (-π) π, reachValue N c x = x := by
  intro h
  have hcont := (reachValue_continuous N c).continuousAt (x := π)
  have hlim : Tendsto (reachValue N c) (𝓝[<] π) (𝓝 (reachValue N c π)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun x => x) =ᶠ[𝓝[<] π] reachValue N c := by
    have hmem : Set.Ioo 0 π ∈ 𝓝[<] π := Ioo_mem_nhdsLT Real.pi_pos
    filter_upwards [hmem] with x hx
    exact (h x ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩).symm
  have hid : Tendsto (fun x : ℝ => x) (𝓝[<] π) (𝓝 π) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h2 : Tendsto (reachValue N c) (𝓝[<] π) (𝓝 π) := hid.congr' hev
  have heq := tendsto_nhds_unique hlim h2
  rw [reachValue_at_pi] at heq
  exact Real.pi_ne_zero heq.symm

noncomputable def reachValue2 (N : ℕ) (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N, c n * Real.sin (2 * (n + 1 : ℝ) * x)

theorem finite_reach_misses_the_turn_tick2 (N : ℕ) (c : ℕ → ℝ) :
    ¬ ∀ x ∈ Set.Ioo (-(π / 2)) (π / 2), reachValue2 N c x = x := by
  intro h
  apply finite_reach_misses_the_turn N (fun n => 2 * c n)
  intro y hy
  have hy2 : y / 2 ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hh := h (y / 2) hy2
  unfold reachValue2 at hh
  unfold reachValue
  have e : ∀ n : ℕ, 2 * (n + 1 : ℝ) * (y / 2) = (n + 1 : ℝ) * y := fun n => by ring
  simp only [e] at hh
  calc ∑ n ∈ Finset.range N, 2 * c n * Real.sin ((n + 1 : ℝ) * y)
      = 2 * ∑ n ∈ Finset.range N, c n * Real.sin ((n + 1 : ℝ) * y) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
    _ = 2 * (y / 2) := by rw [hh]
    _ = y := by ring

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
