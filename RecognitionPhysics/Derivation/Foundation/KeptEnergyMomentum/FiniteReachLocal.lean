import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.FiniteReach

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Real Filter Topology

theorem reachValue_analytic (N : ℕ) (c : ℕ → ℝ) (x : ℝ) : AnalyticAt ℝ (reachValue N c) x := by
  induction N with
  | zero =>
    have h : reachValue 0 c = fun _ => 0 := by
      funext y; unfold reachValue; simp
    rw [h]
    exact analyticAt_const
  | succ N ih =>
    have h : reachValue (N + 1) c =
        fun y => reachValue N c y + c N * Real.sin ((N + 1 : ℝ) * y) := by
      funext y
      unfold reachValue
      rw [Finset.sum_range_succ]
    rw [h]
    have hlin : AnalyticAt ℝ (fun y : ℝ => (N + 1 : ℝ) * y) x := analyticAt_const.mul analyticAt_id
    have hsin : AnalyticAt ℝ (fun y : ℝ => Real.sin ((N + 1 : ℝ) * y)) x := by
      have := (analyticAt_sin (x := (N + 1 : ℝ) * x)).comp hlin
      simpa [Function.comp_def] using this
    exact ih.add (analyticAt_const.mul hsin)

theorem finite_reach_misses_the_turn_anywhere (N : ℕ) (c : ℕ → ℝ) (a b : ℝ) (hab : a < b) :
    ¬ ∀ x ∈ Set.Ioo a b, reachValue N c x = x := by
  intro h
  have hf : AnalyticOnNhd ℝ (reachValue N c) Set.univ := fun x _ => reachValue_analytic N c x
  have hg : AnalyticOnNhd ℝ (fun x : ℝ => x) Set.univ := fun x _ => analyticAt_id
  set z0 : ℝ := (a + b) / 2 with hz0
  have hz : z0 ∈ Set.Ioo a b := ⟨by rw [hz0]; linarith, by rw [hz0]; linarith⟩
  have hev : reachValue N c =ᶠ[𝓝 z0] fun x => x := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with x hx
    exact h x hx
  have heq := hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ (Set.mem_univ z0) hev
  have hpi := heq (Set.mem_univ π)
  rw [reachValue_at_pi] at hpi
  exact Real.pi_ne_zero hpi.symm

def TurnIsTheAlternatingReach : Prop :=
  ∀ x ∈ Set.Ioo (-π) π,
    HasSum (fun n : ℕ => 2 * ((-1 : ℝ) ^ n * Real.sin ((n + 1 : ℝ) * x) / (n + 1 : ℝ))) x

theorem not_turnIsTheAlternatingReach : ¬ TurnIsTheAlternatingReach := by
  intro h
  set f : ℕ → ℝ := fun n => 2 * ((-1 : ℝ) ^ n * Real.sin ((n + 1 : ℝ) * (π / 2)) / (n + 1 : ℝ)) with hf
  have hx : π / 2 ∈ Set.Ioo (-π) π := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs : Summable f := (h _ hx).summable
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b hab => by simpa using hab
  have hsub : Summable (fun k : ℕ => |f (2 * k)|) := hs.abs.comp_injective hinj
  have hval : ∀ k : ℕ, |f (2 * k)| = 2 / (2 * (k : ℝ) + 1) := by
    intro k
    have harg : (((2 * k : ℕ) : ℝ) + 1) * (π / 2) = (k : ℝ) * π + π / 2 := by push_cast; ring
    have hsin : Real.sin ((((2 * k : ℕ) : ℝ) + 1) * (π / 2)) = (-1 : ℝ) ^ k := by
      rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    simp only [hf]
    rw [hsin, hpow]
    push_cast
    rw [abs_mul, abs_div, abs_of_pos hpos, one_mul, abs_pow, abs_neg, abs_one, one_pow]
    norm_num
    ring
  have h2 : Summable (fun k : ℕ => 2 / (2 * (k : ℝ) + 1)) := by
    refine hsub.congr (fun k => ?_)
    exact hval k
  have h3 : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h2
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h3)

def TurnIsTheAlternatingLimit : Prop :=
  ∀ x ∈ Set.Ioo (-π) π, Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
    2 * ((-1 : ℝ) ^ n * Real.sin ((n + 1 : ℝ) * x) / (n + 1 : ℝ))) atTop (𝓝 x)

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
