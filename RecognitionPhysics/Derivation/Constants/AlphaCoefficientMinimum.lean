import RecognitionPhysics.Derivation.Constants.AlphaCoefficientBudget

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (delta_1 VoxelSeamCorrection n_fold_configs)
open FiniteCorrectionFreedom (uniform dilute)

/-- For every fixed cutoff and every positive size restriction, permit
one later order to change by equal increments smaller than the restriction. -/
def OneOrder (p q : ∀ j, VoxelSeamCorrection j) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ m, n+1 < m ∧ (∀ j, m ≠ j → q j = p j) ∧
    ∃ a : ℝ, |a| < ε ∧ ∀ i : Fin (n_fold_configs m), q m i - p m i = a

theorem one_order_minimum {p : ∀ j, VoxelSeamCorrection j} {x : ℝ}
    (h1 : totals p 1 = delta_1) (hp : Tendsto (precision (totals p)) atTop (nhds x))
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) (y r : ℝ) :
    (∃ q, OneOrder p q n ε ∧ Tendsto (spectral (totals q)) atTop (nhds y) ∧
        CoefficientBudget p q r) ↔ |separation - (x-y)| ≤ r := by
  constructor
  · rintro ⟨q,⟨m,hm,h,_⟩,hs,hb⟩
    have he : totals q 1 = delta_1 := by
      rw [totals, h _ (by omega)]
      exact h1
    exact cost_lower he hp hs (aggregate_bound hb)
  · intro hr
    let c := separation - (x-y)
    obtain ⟨m,hm,hc⟩ := dilute (n+1) c hε
    cases m with
    | zero => omega
    | succ k =>
      have he : addOrder (totals p) k c 1 = delta_1 :=
        (unchanged _ _ _ (by omega)).trans h1
      refine ⟨addUniform p k c, ?_, ?_, fun j => le_trans (uniform_budget p k c j) hr⟩
      · refine ⟨k+2,by omega, fun _ hj => untouched p k c hj,
          c / (n_fold_configs (k+2) : ℝ), hc, ?_⟩
        intro i
        simp [addUniform, uniform]
      · rw [uniform_totals]
        exact (changed_limit_iff he hp).mpr (single_limit (totals p) k c)

/-- The original aggregate stream can be represented by uniform rows. -/
def spread (d : ℕ → ℝ) (j : ℕ) : VoxelSeamCorrection j := uniform j (d j)

theorem recover_stream (d : ℕ → ℝ) : totals (spread d) = d := by
  funext j
  exact FiniteCorrectionFreedom.sum_uniform j (d j)

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions
