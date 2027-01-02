import RecognitionPhysics.Derivation.Constants.AlphaCoefficientMinimum
import RecognitionPhysics.Derivation.Constants.AlphaSeriesTolerance

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (AlphaPrecisionHypothesis delta_1 CODATA_alpha_inv)
open AlphaSeriesFreedom (completion completion_value first_step)

/-- The public target is supplied to this construction. -/
def twoTerms : ℕ → ℝ := completion AlphaHigherOrder.alpha_seed delta_1
  (fun _ => delta_1) 1 CODATA_alpha_inv

theorem twoTerms_first : twoTerms 1 = delta_1 := by
  simp [twoTerms, completion]

theorem twoTerms_second : twoTerms 2 = CODATA_alpha_inv - AlphaHigherOrder.alpha_seed := by
  have h := first_step (fun _ => delta_1)
  simp only [twoTerms,completion,show ¬ (2:ℕ) ≤ 1 by decide,if_false]
  rw [h]
  simp

def witness : AlphaPrecisionHypothesis where
  deltas := twoTerms
  delta_1_matches := twoTerms_first
  converges_to_CODATA := by
    rw [twoTerms_first, ← tendsto_add_atTop_iff_nat 2]
    apply Tendsto.congr _ tendsto_const_nhds
    intro n
    exact (completion_value _ _ (fun _ => delta_1) 1 _ (by omega : 1+1 ≤ n+2)).symm

theorem twoTerms_discriminate :
    (∀ j, 2 < j → twoTerms j = 0) ∧ twoTerms 2 < 0 ∧
    Tendsto (precision twoTerms) atTop (nhds CODATA_alpha_inv) ∧
    Tendsto (spectral twoTerms) atTop (nhds (CODATA_alpha_inv - separation)) ∧
    ¬ Tendsto (spectral twoTerms) atTop (nhds CODATA_alpha_inv) := by
  have h : Tendsto (precision twoTerms) atTop (nhds CODATA_alpha_inv) :=
    witness.converges_to_CODATA
  refine ⟨?_,?_,h,prescribed_limit witness,no_shared_limit twoTerms_first h⟩
  · intro j hj
    simp [twoTerms,completion,show ¬ j ≤ 1 by omega,show j ≠ 1+1 by omega]
  · rw [twoTerms_second]
    linarith only [required_tail_intervals.1.2]

theorem change_second_term :
    let e := addOrder twoTerms 0 separation
    (∀ j, j ≠ 2 → e j = twoTerms j) ∧
    e 2 = CODATA_alpha_inv - firstOrder ∧ 0 < e 2 ∧
    Tendsto (spectral e) atTop (nhds CODATA_alpha_inv) := by
  intro e
  have eq : e 2 = CODATA_alpha_inv - firstOrder := by
    simp [e,addOrder,twoTerms_second,← seed_difference]
  have h : e 1 = delta_1 := (unchanged _ _ _ (by decide)).trans twoTerms_first
  refine ⟨fun _ hj => unchanged _ _ _ (Ne.symm hj),eq,?_,?_⟩
  · rw [eq]
    linarith only [required_tail_intervals.2.1]
  · rw [changed_limit_iff h twoTerms_discriminate.2.2.1,sub_self,sub_zero]
    exact single_limit _ _ _

/-- Even one arbitrarily late row of arbitrarily small equal increments
can attain the exact minimum total change for the stated target. -/
theorem prescribed_minimum (a : AlphaPrecisionHypothesis) (n : ℕ)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    (∃ q, OneOrder (spread a.deltas) q n ε ∧
      Tendsto (spectral (totals q)) atTop (nhds CODATA_alpha_inv) ∧
      CoefficientBudget (spread a.deltas) q r) ↔ separation ≤ r := by
  have h : totals (spread a.deltas) 1 = delta_1 := by
    rw [recover_stream,a.delta_1_matches]
  have p : Tendsto (precision (totals (spread a.deltas))) atTop (nhds CODATA_alpha_inv) := by
    rw [recover_stream]
    exact a.converges_to_CODATA
  rw [one_order_minimum h p n hε,sub_self,sub_zero,abs_of_pos separation_pos]

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions
