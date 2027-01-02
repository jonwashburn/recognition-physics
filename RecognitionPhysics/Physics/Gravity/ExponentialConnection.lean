import RecognitionPhysics.Physics.Gravity.ExponentialMetric

namespace RecognitionPhysics.Physics.Gravity.ExponentialConnection

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open ExponentialMetric

def coeff (x : Coord) (a b c : Fin 4) :=
  if a = 0 ∧ b = c ∧ b ≠ 0 then warp x
  else if a ≠ 0 ∧ ((a = b ∧ c = 0) ∨ (a = c ∧ b = 0)) then (1 : ℝ) else 0

theorem coeff_deriv (x : Coord) (k a b c : Fin 4) :
    partialDeriv k (fun y => coeff y a b c) x =
      if a = 0 ∧ b = c ∧ b ≠ 0 ∧ k = 0 then 2 * warp x else 0 := by
  by_cases h : a = 0 ∧ b = c ∧ b ≠ 0
  · obtain ⟨rfl, rfl, hb⟩ := h
    simp [coeff, hb, warp_partial]
  · have hn : ¬(a = 0 ∧ b = c ∧ b ≠ 0 ∧ k = 0) :=
      fun he => h ⟨he.1, he.2.1, he.2.2.1⟩
    simp only [coeff, if_neg h, if_neg hn, partialDeriv_const]

theorem connection (q : ℝ) (hq : q ≠ 0) (x : Coord) (i j k : Fin 4) :
    christoffel (metric q hq) x i j k = coeff x i j k := by
  have h := christoffel_lower (metric q hq) x i j k
  rw [metric_partial, metric_partial, metric_partial] at h
  simp only [entries, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  apply mul_left_cancel₀ (mul_ne_zero hq (weight_ne x i))
  rw [h]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = 0 <;>
    simp [weight, coeff, hi, hj, hk, eq_comm] <;> split_ifs <;> ring

end

end RecognitionPhysics.Physics.Gravity.ExponentialConnection
