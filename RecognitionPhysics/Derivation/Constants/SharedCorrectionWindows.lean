import RecognitionPhysics.Derivation.Constants.CorrectionCapacity
import RecognitionPhysics.Derivation.Constants.AlphaSeriesWindows

/-!
# Two inverse-coupling windows with one bounded correction series

The first row fixes the difference of the readings. A common later
series can move them together. Under independent per-entry bounds, the
exact test is intersection of three closed intervals on one real line.
-/

namespace RecognitionPhysics.Derivation.Constants.CorrectionEnvelope

open Filter AlphaConventions
open AlphaHigherOrder (delta_1 n_fold_configs)
noncomputable section

/-- Both limits must come from the same entries, with a prescribed prefix. -/
def Shared (n : ℕ) (p : Rows) (e : ℕ → ℝ) (a b u v : ℝ) : Prop :=
  ∃ q : Rows, (∀ j ≤ n, q j = p j) ∧
    (∀ k, ∀ i : Fin (n_fold_configs (n+1+k)), |q (n+1+k) i| ≤ e k) ∧
    FitsBoth (totals q) a b u v

variable {n : ℕ} {p : Rows} {e : ℕ → ℝ} {a b u v B r : ℝ}

theorem shared_iff (hn : 1 ≤ n) (h1 : totals p 1 = delta_1) :
    Shared n p e a b u v ↔
      ∃ x, Limited n p e delta_1 x ∧ |x-a| ≤ u ∧ |x-separation-b| ≤ v := by
  have eq (q : Rows) (hp : ∀ j ≤ n, q j = p j) : totals q 1 = delta_1 := by
    simpa only [totals, hp 1 hn] using h1
  constructor
  · rintro ⟨q,hp,hq,x,y,hx,hy,ha,hb⟩
    have hd := ((joint_limit_iff (totals q) 0 0 x y).mp ⟨hx,hy⟩).2
    rw [eq q hp] at hd
    change x-y = separation at hd
    refine ⟨x,⟨q,hp,hq,?_⟩,ha,?_⟩
    · simpa only [precision, eq q hp] using hx
    · rwa [show x-separation = y by linarith only [hd]]
  · rintro ⟨x,⟨q,hp,hq,hx⟩,ha,hb⟩
    have h : Tendsto (precision (totals q)) atTop (nhds x) := by
      simpa only [precision, eq q hp] using hx
    have hy := spectral_limit (d := totals q) h
    rw [eq q hp] at hy
    exact ⟨q,hp,hq,x,x-separation,h,hy,ha,hb⟩

/-- In the precision coordinate the second window has center b + separation. -/
theorem shared_interval (hn : 1 ≤ n) (h1 : totals p 1 = delta_1) :
    Shared n p e a b u v ↔
      ∃ x ∈ Set.Icc (max (a-u) (b+separation-v)) (min (a+u) (b+separation+v)),
        Limited n p e delta_1 x := by
  rw [shared_iff hn h1]
  apply exists_congr
  intro x
  simp only [Set.mem_Icc, max_le_iff, le_min_iff, abs_le]
  constructor
  · rintro ⟨hx,⟨ha,hb⟩,hc,hd⟩
    exact ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,hx⟩
  · rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,hx⟩
    exact ⟨hx,⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Two separate reachability tests and one test independent of the budget.
Every equality is allowed. Negative tolerances are rejected. -/
theorem bounded_shared_iff (hn : 1 ≤ n) (h1 : totals p 1 = delta_1)
    (he : ∀ k, 0 ≤ e k) (hs : HasSum (capacity n e) B) :
    Shared n p e a b u v ↔
      0 ≤ u ∧ 0 ≤ v ∧
      |partialValue n p delta_1 - a| ≤ B + u ∧
      |partialValue n p delta_1 - separation - b| ≤ B + v ∧
      |separation - (a-b)| ≤ u + v := by
  rw [shared_interval hn h1, window_iff he hs]
  simp only [max_le_iff, le_min_iff, abs_le]
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hc,hd⟩,⟨hf,hg⟩,hh,hi⟩
    refine ⟨?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
  · rintro ⟨hu,hv,⟨ha,hb⟩,⟨hc,hd⟩,hf,hg⟩
    refine ⟨⟨⟨?_,?_⟩,?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith

/-- In the nonsummable case, exactly the unrestricted compatibility test survives. -/
theorem divergent_shared_iff (hn : 1 ≤ n) (h1 : totals p 1 = delta_1)
    (he : ∀ k, 0 ≤ e k) (hs : ¬ Summable (capacity n e)) :
    Shared n p e a b u v ↔ 0 ≤ u ∧ 0 ≤ v ∧ |separation - (a-b)| ≤ u + v := by
  constructor
  · rintro ⟨q,hp,_,h⟩
    have hd := necessary (show totals q 1 = delta_1 by
      simpa only [totals, hp 1 hn] using h1) h
    obtain ⟨_,_,_,_,ha,hb⟩ := h
    exact ⟨(abs_nonneg _).trans ha, (abs_nonneg _).trans hb, hd⟩
  · rintro ⟨hu,hv,hd⟩
    obtain ⟨x,ha,hb⟩ := windows_overlap hu hv hd
    exact (shared_iff hn h1).mpr ⟨x,(all_targets_iff n p delta_1 he).mpr hs x,ha,hb⟩

/-- The common error forced by the separation and by each side of the budget. -/
def commonRadius (P B a b : ℝ) : ℝ :=
  max (|separation - (a-b)| / 2) (max (|P-a| - B) (|P-separation-b| - B))

theorem shared_radius_iff (hn : 1 ≤ n) (h1 : totals p 1 = delta_1)
    (he : ∀ k, 0 ≤ e k) (hs : HasSum (capacity n e) B) :
    Shared n p e a b r r ↔ commonRadius (partialValue n p delta_1) B a b ≤ r := by
  rw [bounded_shared_iff hn h1 he hs]
  simp only [commonRadius, max_le_iff]
  constructor
  · rintro ⟨_,_,ha,hb,hd⟩
    refine ⟨?_,?_,?_⟩ <;> linarith
  · rintro ⟨hd,ha,hb⟩
    have hr : 0 ≤ r := le_trans (by positivity) hd
    refine ⟨hr,hr,?_,?_,?_⟩ <;> linarith

theorem least_common_radius (hn : 1 ≤ n) (h1 : totals p 1 = delta_1)
    (he : ∀ k, 0 ≤ e k) (hs : HasSum (capacity n e) B) (a b : ℝ) :
    IsLeast {r | Shared n p e a b r r} (commonRadius (partialValue n p delta_1) B a b) :=
  ⟨(shared_radius_iff hn h1 he hs).mpr le_rfl,
    fun _ h => (shared_radius_iff hn h1 he hs).mp h⟩

end
end RecognitionPhysics.Derivation.Constants.CorrectionEnvelope
