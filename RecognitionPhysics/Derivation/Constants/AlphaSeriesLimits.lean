import RecognitionPhysics.Derivation.Constants.AlphaSeriesComparison

namespace RecognitionPhysics.Derivation.Constants.AlphaConventions

open Filter AlphaFormulaResiduals
open scoped Real
noncomputable section

open AlphaHigherOrder (delta_1)

theorem tail_limit {a x : ℝ} {u v : ℕ → ℝ} (h : ∀ n, u (n + 1) = a + v n) :
    Tendsto u atTop (nhds x) ↔ Tendsto v atTop (nhds (x - a)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  constructor
  · intro e
    exact Tendsto.congr (fun n => by rw [h]; ring) (e.sub_const a)
  · intro e
    have k := e.const_add a
    rw [show a + (x - a) = x by ring] at k
    exact Tendsto.congr (fun n => (h n).symm) k

theorem precision_iff (d : ℕ → ℝ) (x : ℝ) :
    Tendsto (precision d) atTop (nhds x) ↔
      Tendsto (later d) atTop (nhds (x - AlphaHigherOrder.alpha_seed)) :=
  tail_limit (precision_succ d)

theorem spectral_iff {d : ℕ → ℝ} (hd : d 1 = delta_1) (y : ℝ) :
    Tendsto (spectral d) atTop (nhds y) ↔
      Tendsto (later d) atTop (nhds (y - firstOrder)) :=
  tail_limit (spectral_succ hd)

theorem spectral_limit {d : ℕ → ℝ} {x : ℝ} (hp : Tendsto (precision d) atTop (nhds x)) :
    Tendsto (spectral d) atTop (nhds (x - (f_gap - d 1))) :=
  Tendsto.congr (fun n => (spectral_subtraction d n).symm) (hp.sub_const _)

/-- Shifting the truncation indices by arbitrary constants leaves the
criterion unchanged. No absolute convergence assumption is used. -/
theorem joint_limit_iff (d : ℕ → ℝ) (k l : ℕ) (x y : ℝ) :
    (Tendsto (fun n => precision d (n+k)) atTop (nhds x) ∧
      Tendsto (fun n => spectral d (n+l)) atTop (nhds y)) ↔
    Tendsto (precision d) atTop (nhds x) ∧ x - y = f_gap - d 1 := by
  rw [tendsto_add_atTop_iff_nat k,tendsto_add_atTop_iff_nat l]
  refine and_congr_right fun hp => ?_
  have h := spectral_limit hp
  constructor
  · intro q
    linarith only [tendsto_nhds_unique q h]
  · intro e
    rw [show y = x - (f_gap - d 1) by linarith only [e]]
    exact h

theorem same_limit_iff {d : ℕ → ℝ} {x : ℝ}
    (hp : Tendsto (precision d) atTop (nhds x)) :
    Tendsto (spectral d) atTop (nhds x) ↔ d 1 = f_gap := by
  have h := joint_limit_iff d 0 0 x x
  simp only [Nat.add_zero, and_iff_right hp, sub_self] at h
  exact h.trans ⟨fun e => by linarith only [e],fun e => by linarith only [e]⟩

end
end RecognitionPhysics.Derivation.Constants.AlphaConventions
