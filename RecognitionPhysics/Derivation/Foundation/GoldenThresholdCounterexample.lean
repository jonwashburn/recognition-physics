import RecognitionPhysics.Derivation.Foundation.GoldenThreshold

namespace RecognitionPhysics.Derivation.Foundation.GoldenThresholdCounterexample

noncomputable section

open GoldenThreshold
open RecognitionPhysics.Foundation GoldenScaling ObservableComparisons
open CountBrackets OrderedCost LiteralCalibration CalibrationBand CalibrationExtremes

def doubling : ClosedObservableFramework where
  S := ℕ
  T := Nat.succ
  r := fun k => 2 ^ k
  r_pos := fun _ => by positivity
  nontrivial := ⟨0, 1, by norm_num⟩
  S_countable := ⟨id, Function.surjective_id⟩
  no_continuous_moduli := fun f hf => (not_countable (α := ℝ)) ⟨⟨f, hf⟩⟩
  charge := fun _ => 1
  charge_conserved := fun _ => rfl

theorem doubles (k : doubling.S) : doubling.r (doubling.T k) = 2 * doubling.r k := by
  change ℕ at k
  change (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k
  rw [pow_succ, mul_comm]

theorem all_comparisons (e : doubling.S) : ReferenceComparisons doubling e :=
  (comparisons_iff_similarity doubling e).2 ⟨2, doubles⟩

theorem fails_golden : ¬ ∀ k, doubling.r (doubling.T k) = φ * doubling.r k := by
  intro h
  have he : (2 : ℝ) = φ := mul_right_cancel₀ (doubling.r_pos (0 : ℕ)).ne.symm
    ((doubles (0 : ℕ)).symm.trans (h (0 : ℕ)))
  have hq := phi_equation
  rw [← he] at hq
  norm_num at hq

/-- The two occurrences of level one sum to level two. They compare at ratio
    one and the positive error alone makes the threshold test pass. -/
theorem repeated_join {κ ε t : ℝ} (ht : t < ε) :
    Above (affineCost (2 / κ) ε) t (orbitLevels doubling (0 : ℕ)) := by
  refine ⟨1, 1, le_rfl, by decide, ?_, ?_⟩
  · change (2 : ℝ) ^ 2 = 2 ^ 1 + 2 ^ 1
    norm_num
  · rw [joinRatio_equal _ (orbitLevels_pos _ _)]
    simpa [affineCost, NativeReporting.Jcost] using ht

theorem lower_threshold_fails {κ ε : ℝ} (hk : 0 < κ) (he : 0 ≤ ε) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Set.Ioi 0) ∧ Ordered F ∧
      (∀ x, 0 < x → 0 ≤ F x) ∧ Within F κ ε ∧
      ∀ t, t < ε → Above F t (orbitLevels doubling (0 : ℕ)) := by
  refine ⟨affineCost (2 / κ) ε, affine_continuous _ _, affine_ordered (by positivity) _,
    fun x hx => add_nonneg (mul_nonneg (by positivity) (cost_nonneg hx)) he,
    shifted_within hk (by simp [abs_of_nonneg he]), fun _ ht => repeated_join ht⟩

/-- Exact universal soundness threshold under a raw additive error bound. -/
theorem sound_iff {L U ε t : ℝ} (hL : 0 < L) (ho : L ≤ U) (he : 0 ≤ ε) :
    (∀ (W : ClosedObservableFramework) (e base : W.S), ReferenceComparisons W e →
      ∀ F, Varying F L U ε → Above F t (orbitLevels W base) →
        ∀ s, W.r (W.T s) = φ * W.r s) ↔ ε ≤ t := by
  constructor
  · intro h
    by_contra! ht
    obtain ⟨F, _, _, _, hf, hj⟩ := lower_threshold_fails hL he
    exact fails_golden (h doubling (0 : ℕ) (0 : ℕ) (all_comparisons _)
      F (shared_varying ⟨le_rfl, ho⟩ hf) (hj _ ht))
  · intro ht W e base hc F hv hj
    have hb := (abs_le.mp (balance_bound hL hv)).2.trans ht
    exact golden_from_reports W e base hc (by norm_num : (0 : ℝ) < 2)
      NativeReporting.jcost_reports (above_implies_costly hb (orbitLevels_pos W base) hj)

end

end RecognitionPhysics.Derivation.Foundation.GoldenThresholdCounterexample
