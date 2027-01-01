import RecognitionPhysics.Derivation.Foundation.NativePhotonDispersion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFrequencyModulus

open NativePhotonDispersion
open scoped BigOperators

noncomputable section

theorem arsinh_norm_sub_le (x y : ℝ) :
    ‖Real.arsinh x - Real.arsinh y‖ ≤ ‖x - y‖ := by
  have hderiv : ∀ z : ℝ, ‖(Real.sqrt (1 + z ^ 2))⁻¹‖ ≤ 1 := by
    intro z
    rw [Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg z]
  simpa only [one_mul] using
    (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (Real.hasDerivAt_arsinh z).hasDerivWithinAt)
      (fun z _ => hderiv z) (Set.mem_univ y) (Set.mem_univ x))

theorem abs_sqrt_sub_sqrt_le_sqrt_abs_sub
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  rcases le_total x y with hxy | hyx
  · have hsxy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
    rw [abs_of_nonpos (sub_nonpos.mpr hsxy),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    apply Real.le_sqrt_of_sq_le
    have hprod : x ≤ Real.sqrt x * Real.sqrt y := by
      calc
        x = Real.sqrt x * Real.sqrt x := by
          rw [← sq, Real.sq_sqrt hx]
        _ ≤ Real.sqrt x * Real.sqrt y :=
          mul_le_mul_of_nonneg_left hsxy (Real.sqrt_nonneg x)
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  · have hsyx : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
    rw [abs_of_nonneg (sub_nonneg.mpr hsyx),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    apply Real.le_sqrt_of_sq_le
    have hprod : y ≤ Real.sqrt y * Real.sqrt x := by
      calc
        y = Real.sqrt y * Real.sqrt y := by
          rw [← sq, Real.sq_sqrt hy]
        _ ≤ Real.sqrt y * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hsyx (Real.sqrt_nonneg y)
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

theorem latticeSymbol_sub_abs_le (k q : Momentum) :
    |latticeSymbol k - latticeSymbol q| ≤
      2 * ∑ j : Fin 3, |k j - q j| := by
  have hsum :
      |∑ j : Fin 3, (Real.cos (q j) - Real.cos (k j))| ≤
        ∑ j : Fin 3, |k j - q j| := by
    calc
      _ ≤ ∑ j : Fin 3, |Real.cos (q j) - Real.cos (k j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin 3, |q j - k j| :=
        Finset.sum_le_sum (fun j _ => Real.abs_cos_sub_cos_le (q j) (k j))
      _ = ∑ j : Fin 3, |k j - q j| := by
        apply Finset.sum_congr rfl
        intro j _
        rw [abs_sub_comm]
  have heq : latticeSymbol k - latticeSymbol q =
      2 * ∑ j : Fin 3, (Real.cos (q j) - Real.cos (k j)) := by
    unfold latticeSymbol
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

theorem frequency_sub_norm_le {CE : ℝ} (hCE : 0 ≤ CE)
    (k q : Momentum) :
    ‖frequency CE k - frequency CE q‖ ≤
      CE * Real.sqrt (2 * ∑ j : Fin 3, |k j - q j|) := by
  have hk : 0 ≤ latticeSymbol k := latticeSymbol_nonneg k
  have hq : 0 ≤ latticeSymbol q := latticeSymbol_nonneg q
  have harsinh := arsinh_norm_sub_le
    (Real.sqrt (latticeSymbol k) / 2)
    (Real.sqrt (latticeSymbol q) / 2)
  have hsqrt := abs_sqrt_sub_sqrt_le_sqrt_abs_sub hk hq
  have hsymbol := latticeSymbol_sub_abs_le k q
  have hroot :
      Real.sqrt |latticeSymbol k - latticeSymbol q| ≤
        Real.sqrt (2 * ∑ j : Fin 3, |k j - q j|) :=
    Real.sqrt_le_sqrt hsymbol
  rw [Real.norm_eq_abs]
  change |2 * CE * Real.arsinh (Real.sqrt (latticeSymbol k) / 2) -
      2 * CE * Real.arsinh (Real.sqrt (latticeSymbol q) / 2)| ≤ _
  rw [← mul_sub, abs_mul,
    abs_of_nonneg (mul_nonneg (by norm_num) hCE)]
  calc
    2 * CE *
        |Real.arsinh (Real.sqrt (latticeSymbol k) / 2) -
          Real.arsinh (Real.sqrt (latticeSymbol q) / 2)|
        ≤ 2 * CE *
          |Real.sqrt (latticeSymbol k) / 2 -
            Real.sqrt (latticeSymbol q) / 2| := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hCE)
          simpa only [Real.norm_eq_abs] using harsinh
    _ = CE * |Real.sqrt (latticeSymbol k) - Real.sqrt (latticeSymbol q)| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ ≤ CE * Real.sqrt |latticeSymbol k - latticeSymbol q| :=
      mul_le_mul_of_nonneg_left hsqrt hCE
    _ ≤ CE * Real.sqrt (2 * ∑ j : Fin 3, |k j - q j|) :=
      mul_le_mul_of_nonneg_left hroot hCE

theorem frequency_sub_norm_le_of_coordinate_bound
    {CE rho : ℝ} (hCE : 0 ≤ CE)
    (k q : Momentum) (hcoord : ∀ j, |k j - q j| ≤ rho) :
    ‖frequency CE k - frequency CE q‖ ≤ CE * Real.sqrt (6 * rho) := by
  refine (frequency_sub_norm_le hCE k q).trans ?_
  apply mul_le_mul_of_nonneg_left _ hCE
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_three]
  nlinarith [hcoord 0, hcoord 1, hcoord 2]

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFrequencyModulus
