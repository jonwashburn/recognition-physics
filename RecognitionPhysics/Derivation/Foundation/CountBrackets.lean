import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.CountBrackets

noncomputable section

open Set Filter

open scoped Topology

/-- Every positive reading is trapped between two count readings in every
    neighborhood. The two ratios need not be in increasing order. -/
def Bracketed (F : ℝ → ℝ) : Prop :=
  ∀ x, 0 < x → ∀ s ∈ 𝓝 x, ∃ a b : ℚ,
    0 < (a : ℝ) ∧ 0 < (b : ℝ) ∧ (a : ℝ) ∈ s ∧ (b : ℝ) ∈ s ∧ F a ≤ F x ∧ F x ≤ F b

def Ordered (F : ℝ → ℝ) : Prop :=
  (∀ x y, 0 < x → x ≤ y → y ≤ 1 → F y ≤ F x) ∧
  (∀ x y, 1 ≤ x → x ≤ y → F x ≤ F y)

theorem ordered_bracketed {F : ℝ → ℝ} (h : Ordered F) : Bracketed F := by
  intro x hx s hs
  obtain ⟨l, u, ⟨hl, hu⟩, ht⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · obtain ⟨a, ha, ha₁⟩ := exists_rat_btwn (lt_min hu hlt)
    obtain ⟨b, hb, hb₁⟩ := exists_rat_btwn (max_lt hl hx)
    obtain ⟨ha₂, ha₃⟩ := lt_min_iff.mp ha₁
    obtain ⟨hb₂, hb₃⟩ := max_lt_iff.mp hb
    exact ⟨a, b, hx.trans ha, hb₃, ht ⟨hl.trans ha, ha₂⟩, ht ⟨hb₂, hb₁.trans hu⟩,
      h.1 x a hx ha.le ha₃.le, h.1 b x hb₃ hb₁.le hlt.le⟩
  · exact ⟨1, 1, by norm_num, by norm_num, by simpa using ht ⟨hl, hu⟩,
      by simpa using ht ⟨hl, hu⟩, by simp, by simp⟩
  · obtain ⟨a, ha, ha₁⟩ := exists_rat_btwn (max_lt hl hgt)
    obtain ⟨b, hb, hb₁⟩ := exists_rat_btwn hu
    obtain ⟨ha₂, ha₃⟩ := max_lt_iff.mp ha
    exact ⟨a, b, zero_lt_one.trans ha₃, hx.trans hb, ht ⟨ha₂, ha₁.trans hu⟩,
      ht ⟨hl.trans hb, hb₁⟩, h.2 a x ha₃.le ha₁.le, h.2 x b hgt.le hb.le⟩

theorem positive_counts (q : ℚ) (hq : 0 < (q : ℝ)) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (q : ℝ) = (a : ℝ) / (b : ℝ) := by
  have hp : 0 < q := by exact_mod_cast hq
  have hn := Rat.num_pos.mpr hp
  refine ⟨q.num.toNat, q.den, by omega, q.den_pos, ?_⟩
  rw [Rat.cast_def]
  have he : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  rw [he]

/-- The bounding functions need continuity only at the point in question. -/
theorem extend_at {F L U : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hF : Bracketed F) (hL : ContinuousAt L x) (hU : ContinuousAt U x)
    (h : ∀ q : ℚ, 0 < (q : ℝ) → L q ≤ F q ∧ F q ≤ U q) :
    L x ≤ F x ∧ F x ≤ U x := by
  constructor
  · by_contra! he
    have hs := hL.preimage_mem_nhds (isOpen_Ioi.mem_nhds (show L x ∈ Ioi (F x) from he))
    obtain ⟨a, _, ha, _, h₁, _, h₂, _⟩ := hF x hx _ hs
    exact not_lt_of_ge ((h a ha).1.trans h₂) h₁
  · by_contra! he
    have hs := hU.preimage_mem_nhds (isOpen_Iio.mem_nhds (show U x ∈ Iio (F x) from he))
    obtain ⟨_, b, _, hb, _, h₁, _, h₂⟩ := hF x hx _ hs
    exact not_lt_of_ge (h₂.trans (h b hb).2) h₁

theorem extend_band {F L U : ℝ → ℝ} (hF : Bracketed F)
    (hL : ContinuousOn L (Ioi 0)) (hU : ContinuousOn U (Ioi 0))
    (h : ∀ a b : ℕ, 0 < a → 0 < b →
      L ((a : ℝ) / b) ≤ F ((a : ℝ) / b) ∧ F ((a : ℝ) / b) ≤ U ((a : ℝ) / b)) :
    ∀ x, 0 < x → L x ≤ F x ∧ F x ≤ U x := by
  intro x hx
  apply extend_at hx hF (hL.continuousAt (isOpen_Ioi.mem_nhds hx))
    (hU.continuousAt (isOpen_Ioi.mem_nhds hx))
  intro q hq
  obtain ⟨a, b, ha, hb, he⟩ := positive_counts q hq
  rw [he]
  exact h a b ha hb

end

end RecognitionPhysics.Derivation.Foundation.CountBrackets
