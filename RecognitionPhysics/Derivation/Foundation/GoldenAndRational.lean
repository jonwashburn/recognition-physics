import RecognitionPhysics.Derivation.Foundation.RatioProgression
import RecognitionPhysics.Foundation.GoldenScaling

/-!
# Two scales can remove every gap

A positive quotient family with a gap cannot contain both a golden step
and a nonunit rational step. Each nonzero integral power of the golden
ratio is irrational. Two members of one geometric progression instead
satisfy an integral power relation. This concerns a shared family only.
-/

namespace RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily

open Real Set RecognitionPhysics.Foundation.GoldenScaling

noncomputable section

variable {S : Set ℝ}

/-- On a nontrivial progression any other scale can be compared with a fixed
one by an integer power relation. -/
theorem power_relation (h : RatioFamily S) (gap : HasGap S) {x y : ℝ}
    (hx : x ∈ S) (hy : y ∈ S) (ne : y ≠ 1) :
    ∃ m n : ℤ, m ≠ 0 ∧ x ^ m = y ^ n := by
  obtain ⟨b,⟨_,eq⟩,_⟩ := (h.gap_iff ⟨y,hy,ne⟩).mp gap
  rw [eq] at hx hy
  obtain ⟨n,rfl⟩ := hx
  obtain ⟨m,rfl⟩ := hy
  refine ⟨m,n,fun e => ne (by simp [e]),?_⟩
  rw [← zpow_mul,← zpow_mul,mul_comm]

theorem golden_succ_irrational (k : ℕ) : Irrational (φ ^ (k + 1)) := by
  change Irrational (goldenRatio ^ (k + 1))
  rw [← goldenRatio_mul_fib_succ_add_fib]
  have hp : Nat.fib (k+1) ≠ 0 := (Nat.fib_pos.mpr (Nat.succ_pos _)).ne'
  exact (goldenRatio_irrational.mul_natCast hp).add_natCast _

theorem golden_power_irrational (m : ℤ) (hm : m ≠ 0) : Irrational (φ ^ m) := by
  cases m with
  | ofNat k =>
    cases k with
    | zero => exact (hm rfl).elim
    | succ k => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using golden_succ_irrational k
  | negSucc k =>
    change Irrational (φ ^ (-((k + 1 : ℕ) : ℤ)))
    rw [zpow_neg,zpow_natCast]
    exact (golden_succ_irrational k).inv

theorem rational_exclusion (h : RatioFamily S) (gap : HasGap S) (gold : φ ∈ S)
    (q : ℚ) (rat : (q : ℝ) ∈ S) : q = 1 := by
  by_contra ne
  have hn : (q : ℝ) ≠ 1 := by exact_mod_cast ne
  obtain ⟨m,n,hm,eq⟩ := h.power_relation gap gold rat hn
  exact (golden_power_irrational m hm).ne_rat (q ^ n) (by push_cast; exact eq)

/-- Any positive rational ratio besides balance is enough. -/
theorem golden_rational_dense (h : RatioFamily S) (gold : φ ∈ S)
    (q : ℚ) (ne : q ≠ 1) (rat : (q : ℝ) ∈ S) :
    ∀ a b : ℝ, 0 < a → a < b → ∃ x ∈ S, a < x ∧ x < b :=
  h.no_gap_iff_dense.mp (fun gap => ne (h.rational_exclusion gap gold q rat))

/-- One successive orbit quotient and one nonunit rational comparison in
the same family preclude a positive cost gap. The additive reading and
costly join hypotheses are exactly those used to determine the scale. -/
theorem orbit_cost_near_zero (h : RatioFamily S) {G : Type*} [AddCommGroup G]
    (F : ClosedObservableFramework) (s : F.S) (A : G →+ G) (R : AdditiveReading F A)
    (positive : ∀ x : G, 0 < R.value x → 0 < R.value (A x))
    (join : InitialCostlyJoin (orbitLevels F s))
    (step : F.r (F.T s) / F.r s ∈ S)
    (q : ℚ) (ne : q ≠ 1) (rat : (q : ℝ) ∈ S) :
    ∀ r d : ℝ, 0 < r → 0 < d →
      ∃ x ∈ S, x ≠ 1 ∧ |x - 1| < r ∧ LawOfExistence.defect x < d := by
  rw [framework_scales_phi F s A R positive join s,
    mul_div_cancel_right₀ _ (F.r_pos s).ne'] at step
  exact (no_gap_iff h.positive).mp (fun gap => ne (h.rational_exclusion gap step q rat))

end

end RecognitionPhysics.Derivation.Foundation.DiscretenessForcing.RatioFamily
