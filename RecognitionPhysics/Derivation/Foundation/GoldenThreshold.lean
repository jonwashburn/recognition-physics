import RecognitionPhysics.Derivation.Foundation.CalibrationExtremes
import RecognitionPhysics.Foundation.ObservableComparisons

namespace RecognitionPhysics.Derivation.Foundation.GoldenThreshold

noncomputable section
open RecognitionPhysics.Foundation GoldenScaling ObservableComparisons
open CountBrackets OrderedCost LiteralCalibration CalibrationBand CalibrationExtremes

def Above (F : ℝ → ℝ) (t : ℝ) (s : ℕ → ℝ) : Prop :=
  ReportedJoin (fun x => F x - t) s

theorem balance_bound {F : ℝ → ℝ} {L U ε : ℝ} (hL : 0 < L)
    (h : Varying F L U ε) : |F 1| ≤ ε := by
  obtain ⟨κ, hk, he⟩ := h 1 1 Nat.one_pos Nat.one_pos
  rw [reading_eq (hL.trans_le hk.1) (by norm_num) (by norm_num)] at he
  norm_num [NativeReporting.Jcost] at he
  exact he

/-- A threshold at least as large as the balanced reading rules out every
    repeated-part witness and forces a genuinely unequal join ratio. -/
theorem above_implies_costly {F : ℝ → ℝ} {t : ℝ} {s : ℕ → ℝ}
    (hb : F 1 ≤ t) (hs : ∀ n, 0 < s n) (hj : Above F t s) : InitialCostlyJoin s := by
  obtain ⟨a, b, hab, hb₁, he, hp⟩ := hj
  have hn : joinRatio s a b 0 ≠ 1 := by
    intro hh
    rw [hh] at hp
    linarith
  exact ⟨a, b, hab, hb₁, he, (cost_pos_iff (div_pos (hs _) (hs _))).2 hn⟩

theorem above_iff {F : ℝ → ℝ} {t : ℝ} {s : ℕ → ℝ}
    (hb : F 1 ≤ t) (hs : ∀ n, 0 < s n) :
    Above F t s ↔ s 2 = s 1 + s 0 ∧ t < F (s 1 / s 0) := by
  constructor
  · rintro ⟨a, b, hab, hb₁, he, hp⟩
    have hn : a ≠ b := by
      rintro rfl
      rw [joinRatio_equal s hs] at hp
      linarith
    have h₁ : a = 0 := by omega
    have h₂ : b = 1 := by omega
    subst a b
    exact ⟨he.trans (add_comm _ _), sub_pos.mp hp⟩
  · rintro ⟨he, hp⟩
    exact ⟨0, 1, by decide, by decide, he.trans (add_comm _ _), sub_pos.mpr hp⟩

theorem varying_costly_iff {F : ℝ → ℝ} {L U : ℝ} {s : ℕ → ℝ} (hL : 0 < L)
    (ho : L ≤ U) (hF : Bracketed F) (hr : Varying F L U 0) (hs : ∀ n, 0 < s n) :
    ReportedJoin F s ↔ InitialCostlyJoin s := by
  constructor
  · intro hj
    have hb := (abs_le.mp (balance_bound hL hr)).2
    apply above_implies_costly hb hs
    simpa [Above] using hj
  · rintro ⟨a, b, hab, hb, he, hc⟩
    have hp : 0 < joinRatio s a b 0 := div_pos (hs _) (hs _)
    have h₁ := ((varying_iff hL ho le_rfl hF).1 hr _ hp).1
    have hu := hL.trans_le ho
    have h₂ : 0 < NativeReporting.Jcost (joinRatio s a b 0) := hc
    have h₃ := mul_pos (show 0 < 2 / U by positivity) h₂
    exact ⟨a, b, hab, hb, he, by linarith⟩

/-- Soundness uses only the count at balance. No regularity hypothesis on F. -/
theorem golden_above (W : ClosedObservableFramework) (e base : W.S)
    (hcomp : ReferenceComparisons W e) {F : ℝ → ℝ} {L U ε : ℝ}
    (hL : 0 < L) (hr : Varying F L U ε) (hj : Above F ε (orbitLevels W base)) :
    ∀ s, W.r (W.T s) = φ * W.r s := by
  have hb := (abs_le.mp (balance_bound hL hr)).2
  exact golden_from_reports W e base hcomp (by norm_num : (0 : ℝ) < 2)
    NativeReporting.jcost_reports (above_implies_costly hb (orbitLevels_pos W base) hj)

end

end RecognitionPhysics.Derivation.Foundation.GoldenThreshold
