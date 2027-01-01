import RecognitionPhysics.Derivation.Cost.Ndim.Uniqueness

namespace RecognitionPhysics.Derivation
namespace Cost
namespace Ndim
namespace ApproxFactorCrossEvalGap

open Classical

lemma jcost_pair_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |Jcost a - Jcost b| ≤
      (1 / 2 : ℝ) * |a - b| * (1 + (a * b)⁻¹) := by
  have hab : 0 < a * b := mul_pos ha hb
  have hdiff :
      Jcost a - Jcost b = (1 / 2 : ℝ) * (a - b) * (1 - (a * b)⁻¹) := by
    unfold Jcost
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hab0 : a * b ≠ 0 := ne_of_gt hab
    field_simp [ha0, hb0, hab0]
    ring
  have habs :
      |Jcost a - Jcost b| =
        (1 / 2 : ℝ) * |a - b| * |1 - (a * b)⁻¹| := by
    rw [hdiff]
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hle : |1 - (a * b)⁻¹| ≤ 1 + (a * b)⁻¹ := by
    have hinv : 0 ≤ (a * b)⁻¹ := le_of_lt (inv_pos.mpr hab)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  calc
    |Jcost a - Jcost b|
        = (1 / 2 : ℝ) * |a - b| * |1 - (a * b)⁻¹| := habs
    _ ≤ (1 / 2 : ℝ) * |a - b| * (1 + (a * b)⁻¹) := by
          gcongr

theorem approx_factor_cross_eval_gap {n : ℕ}
    (α : Vec n) (eps : ℝ) (heps : 0 ≤ eps)
    (F H : Vec n → ℝ) (G K : ℝ → ℝ)
    (hG : ∀ {u : ℝ}, 0 < u → G u = Jcost u)
    (hK : ∀ {u : ℝ}, 0 < u → K u = Jcost u)
    (hF : ∀ x, |F x - G (aggregate α x)| ≤ eps)
    (hH : ∀ x, |H x - K (aggregate α x)| ≤ eps)
    (x y : Vec n) :
    |F x - H y| ≤
      (2 : ℝ) * eps +
        (1 / 2 : ℝ) * |aggregate α x - aggregate α y| *
          (1 + (aggregate α x * aggregate α y)⁻¹) := by

  let Fstar : Vec n → ℝ := fun z => G (aggregate α z)
  let Hstar : Vec n → ℝ := fun z => K (aggregate α z)
  have hFstar : ∀ z, Fstar z = JcostN α z :=
    forced_of_scalar_uniqueness Fstar α G (fun _ => rfl) hG
  have hHstar : ∀ z, Hstar z = JcostN α z :=
    forced_of_scalar_uniqueness Hstar α K (fun _ => rfl) hK
  have hx : 0 < aggregate α x := aggregate_pos α x
  have hy : 0 < aggregate α y := aggregate_pos α y
  have hgap : |JcostN α x - JcostN α y| ≤
      (1 / 2 : ℝ) * |aggregate α x - aggregate α y| *
        (1 + (aggregate α x * aggregate α y)⁻¹) := by
    have hx' : JcostN α x = Jcost (aggregate α x) := JcostN_eq_Jcost_aggregate α x
    have hy' : JcostN α y = Jcost (aggregate α y) := JcostN_eq_Jcost_aggregate α y
    simpa [hx', hy'] using jcost_pair_gap hx hy
  have hFnear : |F x - JcostN α x| ≤ eps := by
    have hxeq : G (aggregate α x) = JcostN α x := by
      simpa [Fstar] using hFstar x
    simpa [hxeq] using hF x
  have hHnear : |H y - JcostN α y| ≤ eps := by
    have hyeq : K (aggregate α y) = JcostN α y := by
      simpa [Hstar] using hHstar y
    simpa [hyeq] using hH y
  have _ := heps
  calc
    |F x - H y|
        ≤ |F x - JcostN α x| + |JcostN α x - JcostN α y| + |JcostN α y - H y| := by
          calc
            |F x - H y|
                ≤ |F x - JcostN α x| + |JcostN α x - H y| :=
                  abs_sub_le (F x) (JcostN α x) (H y)
            _ ≤ |F x - JcostN α x| + (|JcostN α x - JcostN α y| + |JcostN α y - H y|) := by
                  gcongr
                  exact abs_sub_le (JcostN α x) (JcostN α y) (H y)
            _ = |F x - JcostN α x| + |JcostN α x - JcostN α y| + |JcostN α y - H y| := by
                  abel
    _ ≤ eps +
          ((1 / 2 : ℝ) * |aggregate α x - aggregate α y| *
            (1 + (aggregate α x * aggregate α y)⁻¹)) +
          eps := by
          have hHy : |JcostN α y - H y| ≤ eps := by
            simpa [abs_sub_comm] using hHnear
          gcongr
    _ = (2 : ℝ) * eps +
          (1 / 2 : ℝ) * |aggregate α x - aggregate α y| *
            (1 + (aggregate α x * aggregate α y)⁻¹) := by
          ring

end ApproxFactorCrossEvalGap
end Ndim
end Cost
end RecognitionPhysics.Derivation
