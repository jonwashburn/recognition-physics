import RecognitionPhysics.Physics.Gravity.ExponentialConnection

namespace RecognitionPhysics.Physics.Gravity.ExponentialCurvature

noncomputable section

open scoped ContDiff Topology Matrix.Norms.Elementwise

open ExponentialMetric ExponentialConnection

theorem row (x : Coord) (a i : Fin 4) (u : Fin 4 → ℝ) :
    (∑ l, coeff x a i l * u l) =
      if a = 0 then (if i = 0 then 0 else warp x * u i)
      else if i = 0 then u a else if a = i then u 0 else 0 := by
  by_cases ha : a = 0
  · subst a
    by_cases hi : i = 0 <;> simp [coeff, hi, ite_mul]
  · by_cases hi : i = 0
    · simp [coeff, ha, hi, ite_mul]
    · by_cases h : a = i
      · subst a
        simp [coeff, hi, ite_mul]
      · simp [coeff, ha, hi, h]

def base (x : Coord) (i j : Fin 4) := if i = j then weight x i else 0

variable (q : ℝ) (hq : q ≠ 0)

set_option maxHeartbeats 1000000 in
theorem curvature (x : Coord) (a b i j : Fin 4) :
    riemann (metric q hq) x a b i j =
      (if a = i then base x b j else 0) - (if a = j then base x b i else 0) := by
  have he (y : Coord) (r s t : Fin 4) : christoffelOf (metric q hq).val y r s t =
      coeff y r s t := connection q hq y r s t
  simp only [riemann, riemannOf, he, coeff_deriv, Finset.sum_sub_distrib,
    row x a i (fun l => coeff x l j b), row x a j (fun l => coeff x l i b)]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hi : i = 0 <;>
    by_cases hj : j = 0 <;> simp [base, coeff, weight, ha, hb, hi, hj, eq_comm] <;>
      split_ifs <;> ring

theorem ricci_formula (x : Coord) (i j : Fin 4) :
    ricci (metric q hq) x i j = 3 * base x i j := by
  change (∑ a, riemann (metric q hq) x a i a j) = _
  simp [curvature, Finset.sum_sub_distrib]
  ring

end

end RecognitionPhysics.Physics.Gravity.ExponentialCurvature
