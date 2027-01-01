import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

open Filter Topology

noncomputable section

theorem inv_cube_le_telescope (x : ℝ) (hx : 1 ≤ x) :
    1 / (x + 1) ^ 3 ≤ 1 / (2 * x ^ 2) - 1 / (2 * (x + 1) ^ 2) := by
  have h0 : 0 < x := by linarith
  have key : 1 / (2 * x ^ 2) - 1 / (2 * (x + 1) ^ 2) - 1 / (x + 1) ^ 3 = (3 * x + 1) / (2 * x ^ 2 * (x + 1) ^ 3) := by
    field_simp
    ring
  have : 0 ≤ (3 * x + 1) / (2 * x ^ 2 * (x + 1) ^ 3) := by positivity
  linarith

theorem tail_bound (e : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (S : ℕ)
    (hS : ∀ s, S ≤ s → |(s : ℝ) ^ 3 * (e s - e (s - 1))| ≤ ε) (r : ℕ) (hr : 1 ≤ r) (hrS : S ≤ r) (k : ℕ) :
    |e r - e (r + k)| ≤ ε * (1 / (2 * (r : ℝ) ^ 2) - 1 / (2 * ((r : ℝ) + k) ^ 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := hS (r + k + 1) (by omega)
    rw [show r + k + 1 - 1 = r + k by omega] at hs
    have hx : (1 : ℝ) ≤ (r : ℝ) + k := by
      have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have h2 : (0 : ℝ) ≤ k := by positivity
      linarith
    have hpos : (0 : ℝ) < ((r : ℝ) + k + 1) ^ 3 := by positivity
    have hcast : ((r + k + 1 : ℕ) : ℝ) = (r : ℝ) + k + 1 := by push_cast; ring
    rw [hcast, abs_mul, abs_of_pos hpos] at hs
    have hstep : |e (r + k + 1) - e (r + k)| ≤ ε * (1 / ((r : ℝ) + k + 1) ^ 3) := by
      rw [mul_one_div, le_div_iff₀ hpos]; linarith
    have htel := mul_le_mul_of_nonneg_left (inv_cube_le_telescope ((r : ℝ) + k) hx) hε
    have hcast2 : ((r : ℝ) + ((k + 1 : ℕ) : ℝ)) = (r : ℝ) + k + 1 := by push_cast; ring
    rw [hcast2, show r + (k + 1) = r + k + 1 by omega]
    calc |e r - e (r + k + 1)| ≤ |e r - e (r + k)| + |e (r + k) - e (r + k + 1)| := abs_sub_le _ _ _
      _ ≤ ε * (1 / (2 * (r : ℝ) ^ 2) - 1 / (2 * ((r : ℝ) + k) ^ 2)) + ε * (1 / ((r : ℝ) + k + 1) ^ 3) := by
          rw [abs_sub_comm (e (r + k))]; exact add_le_add ih hstep
      _ ≤ ε * (1 / (2 * (r : ℝ) ^ 2) - 1 / (2 * ((r : ℝ) + k + 1) ^ 2)) := by linarith

theorem sq_mul_tendsto_zero_of_cube_diff (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (h3 : Tendsto (fun r : ℕ => (r : ℝ) ^ 3 * (e r - e (r - 1))) atTop (𝓝 0)) :
    Tendsto (fun r : ℕ => (r : ℝ) ^ 2 * e r) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp h3) δ hδ
  refine ⟨max S 1, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_of_max_le_right hr
  have hrS : S ≤ r := le_of_max_le_left hr
  have hS' : ∀ s, S ≤ s → |(s : ℝ) ^ 3 * (e s - e (s - 1))| ≤ δ := fun s hs => by
    have := hS s hs
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  have hb := tail_bound e δ hδ.le S hS' r hr1 hrS
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hlim : |e r| ≤ δ / (2 * (r : ℝ) ^ 2) := by
    have hk1 : Tendsto (fun k : ℕ => |e (r + k)|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ => e (r + k)) atTop (𝓝 0) := by
        have := he.comp (tendsto_add_atTop_nat r)
        exact this.congr (fun k => by simp [Function.comp, add_comm])
      simpa using h0.abs
    have hk2 : Tendsto (fun k : ℕ => 1 / (2 * ((r : ℝ) + k) ^ 2)) atTop (𝓝 0) := by
      have ha : Tendsto (fun k : ℕ => (r : ℝ) + k) atTop atTop :=
        tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      have hb2 : Tendsto (fun k : ℕ => 2 * ((r : ℝ) + k) ^ 2) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) ((tendsto_pow_atTop two_ne_zero).comp ha)
      simpa only [one_div] using hb2.inv_tendsto_atTop
    have hk : Tendsto (fun k : ℕ => |e (r + k)| + δ * (1 / (2 * (r : ℝ) ^ 2) - 1 / (2 * ((r : ℝ) + k) ^ 2))) atTop
        (𝓝 (0 + δ * (1 / (2 * (r : ℝ) ^ 2) - 0))) :=
      hk1.add ((tendsto_const_nhds.sub hk2).const_mul δ)
    have hle : ∀ k : ℕ, |e r| ≤ |e (r + k)| + δ * (1 / (2 * (r : ℝ) ^ 2) - 1 / (2 * ((r : ℝ) + k) ^ 2)) := by
      intro k
      have h1 := hb k
      have h2 := abs_sub_abs_le_abs_sub (e r) (e (r + k))
      linarith
    have := ge_of_tendsto hk (Eventually.of_forall hle)
    rw [zero_add, sub_zero, mul_one_div] at this
    exact this
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (by positivity)]
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
  calc (r : ℝ) ^ 2 * |e r| ≤ (r : ℝ) ^ 2 * (δ / (2 * (r : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hlim hr2.le
    _ = δ / 2 := by field_simp
    _ < δ := by linarith

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
