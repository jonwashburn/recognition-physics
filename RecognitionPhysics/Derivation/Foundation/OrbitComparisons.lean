import RecognitionPhysics.Derivation.Foundation.HierarchyRealization
import RecognitionPhysics.Foundation.ObservableComparisons

namespace RecognitionPhysics.Derivation.Foundation.OrbitComparisons

open ClosedFramework HierarchyRealization
open RecognitionPhysics.Foundation
open ObservableComparisons

noncomputable section

/-- The lift in no_moduli_forces_uniform_ratios conflicts with the carrier
already at one index. No assumption on the ratios enters this argument. -/
theorem no_universal_lift (F : ClosedObservableFramework) :
    ¬ (∀ (_k : ℕ) (v : ℝ), 0 < v → ∃ s : F.S, F.r s = v) := by
  intro h
  choose lift hl using fun t : ℝ => h 0 (Real.exp t) (Real.exp_pos t)
  apply F.no_continuous_moduli lift
  intro x y he
  exact Real.exp_injective ((hl x).symm.trans ((congrArg F.r he).trans (hl y)))

/-- The two public structures have the same fields. -/
def observable (F : ClosedObservableFramework) : GoldenScaling.ClosedObservableFramework :=
  ⟨F.S, F.T, F.r, F.r_pos, F.nontrivial, F.S_countable, F.no_continuous_moduli,
    F.charge, F.charge_conserved⟩

/-- At each step compare positive numbers of copies of two consecutive
states. A strict inequality may turn into a tie but cannot reverse. -/
def Adjacent (F : ClosedObservableFramework) (s : F.S) : Prop :=
  ∀ k m n : ℕ, 0 < m → 0 < n →
    NoReversal (observable F) (F.T^[k + 1] s) (F.T^[k] s) m n

def level (F : ClosedObservableFramework) (s : F.S) (k : ℕ) : ℝ :=
  F.r (F.T^[k] s)

theorem pair_iff (F : GoldenScaling.ClosedObservableFramework) (x e : F.S) :
    (∀ m n : ℕ, 0 < m → 0 < n → NoReversal F x e m n) ↔
    F.r (F.T x) / F.r (F.T e) = F.r x / F.r e := by
  constructor
  · intro h
    apply le_antisymm
    · by_contra! hg
      obtain ⟨m, n, hm, hn, hl, hr⟩ :=
        separating_counts (div_pos (F.r_pos x) (F.r_pos e)) hg
      exact hr.not_ge (((no_reversal_iff F x e m n).mp (h m n hm hn)).1 hl)
    · by_contra! hg
      obtain ⟨m, n, hm, hn, hl, hr⟩ :=
        separating_counts (div_pos (F.r_pos (F.T x)) (F.r_pos (F.T e))) hg
      exact hl.not_ge (((no_reversal_iff F x e m n).mp (h m n hm hn)).2 hr)
  · intro he m n _ _
    rw [no_reversal_iff, he]
    exact ⟨le_of_lt, le_of_lt⟩

/-- Only comparisons on the given orbit enter the equivalence. -/
theorem adjacent_iff (F : ClosedObservableFramework) (s : F.S) :
    Adjacent F s ↔ ∀ j k, level F s (j + 1) / level F s j =
      level F s (k + 1) / level F s k := by
  let r := fun k : ℕ => level F s (k + 1) / level F s k
  have step (k : ℕ) :
      (∀ m n, 0 < m → 0 < n →
        NoReversal (observable F) (F.T^[k + 1] s) (F.T^[k] s) m n) ↔
        r (k + 1) = r k := by
    rw [pair_iff]
    change F.r (F.T (F.T^[k + 1] s)) / F.r (F.T (F.T^[k] s)) = r k ↔ _
    rw [← Function.iterate_succ_apply' F.T (k + 1) s, ← Function.iterate_succ_apply' F.T k s]
    rfl
  constructor
  · intro h
    have constant (j : ℕ) : r j = r 0 := by
      induction j with
      | zero => rfl
      | succ i ih => exact ((step i).mp (h i)).trans ih
    exact fun j k => (constant j).trans (constant k).symm
  · exact fun h k => (step k).mpr (h (k + 1) k)

/-- The positive third-level sum gives growth once adjacent ratios agree. -/
def hierarchy (F : ClosedObservableFramework) (s : F.S) (hc : Adjacent F s)
    (ha : level F s 2 = level F s 1 + level F s 0) : RealizedHierarchy F where
  baseState := s
  levels := level F s
  levels_eq := fun _ => rfl
  levels_pos := fun _ => F.r_pos _
  growth := by
    rw [← (adjacent_iff F s).mp hc 1 0, one_lt_div (show 0 < level F s 1 from F.r_pos _)]
    exact ha.symm ▸ lt_add_of_pos_right _ (show 0 < level F s 0 from F.r_pos _)
  ratio_self_similar := fun k => (adjacent_iff F s).mp hc (k + 1) k
  additive_posting := ha

/-- Growth, a common ratio and the value of the ratio are consequences. -/
theorem golden_iff (F : ClosedObservableFramework) (s : F.S) :
    (Adjacent F s ∧ level F s 2 = level F s 1 + level F s 0) ↔
      ∀ k, level F s (k + 1) = PhiForcing.φ * level F s k := by
  constructor
  · rintro ⟨hc, ha⟩ k
    have h : level F s 1 / level F s 0 = PhiForcing.φ :=
      realized_hierarchy_forces_phi F (hierarchy F s hc ha)
    exact (div_eq_iff (show 0 < level F s k from F.r_pos _).ne').mp
      (((adjacent_iff F s).mp hc k 0).trans h)
  · intro h
    have ratio (k : ℕ) : level F s (k + 1) / level F s k = PhiForcing.φ :=
      (div_eq_iff (show 0 < level F s k from F.r_pos _).ne').mpr (h k)
    refine ⟨(adjacent_iff F s).mpr (fun j k => (ratio j).trans (ratio k).symm), ?_⟩
    rw [h 1, h 0, ← mul_assoc, ← sq, PhiForcing.phi_equation, add_mul, one_mul]

/-- The same criterion applies when a literal population report supplies
the evidence that the two summands in the join were different. -/
theorem golden_from_join (F : ClosedObservableFramework) (s : F.S) (hc : Adjacent F s)
    {cost : ℝ → ℝ} {κ : ℝ} (hp : 0 < κ) (hr : NativeReporting.ReportsNativeLinear cost κ)
    (hj : ReportedJoin cost (level F s)) :
    ∀ k, level F s (k + 1) = PhiForcing.φ * level F s k :=
  (golden_iff F s).mp ⟨hc, join_is_additive (balanced_report hp hr)
    (fun _ => F.r_pos _) hj⟩

/-- A countable framework realizing the comparison and addition premises. -/
def powers : ClosedObservableFramework where
  S := ℕ
  T := Nat.succ
  r := fun n => PhiForcing.φ ^ n
  r_pos := fun n => pow_pos (zero_lt_one.trans PhiForcing.phi_gt_one) n
  nontrivial := ⟨0, 1, by simpa using PhiForcing.phi_gt_one.ne⟩
  S_countable := ⟨id, Function.surjective_id⟩
  no_continuous_moduli := fun _ hi => not_countable (α := ℝ) hi.countable
  charge := fun _ => 1
  charge_conserved := fun _ => rfl

theorem powers_realize : Adjacent powers (0 : ℕ) ∧
    level powers (0 : ℕ) 2 = level powers (0 : ℕ) 1 + level powers (0 : ℕ) 0 := by
  apply (golden_iff powers _).mpr
  intro k
  unfold level
  rw [Function.iterate_succ_apply']
  change PhiForcing.φ ^ (Nat.succ^[k] 0 + 1) = PhiForcing.φ * PhiForcing.φ ^ (Nat.succ^[k] 0)
  rw [pow_succ, mul_comm]

/-- The positive rational readings are all available. The update adds one. -/
def rationals : ClosedObservableFramework where
  S := {q : ℚ // 0 < q}
  T := fun x => ⟨x.val + 1, add_pos x.property zero_lt_one⟩
  r := fun x => (x.val : ℝ)
  r_pos := fun x => Rat.cast_pos.mpr x.property
  nontrivial := ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩
  S_countable := by
    letI : Nonempty {q : ℚ // 0 < q} := ⟨⟨1, by norm_num⟩⟩
    exact exists_surjective_nat _
  no_continuous_moduli := fun _ hi => not_countable (α := ℝ) hi.countable
  charge := fun _ => 1
  charge_conserved := fun _ => rfl

def start : rationals.S := (⟨1, by norm_num⟩ : {q : ℚ // 0 < q})

theorem rational_lifts : ∀ (_k : ℕ) (v : ℚ), 0 < v → ∃ s : rationals.S, rationals.r s = v :=
  fun _ v hv => ⟨(⟨v, hv⟩ : {q : ℚ // 0 < q}), rfl⟩

theorem rational_levels (k : ℕ) : level rationals start k = (k : ℝ) + 1 := by
  induction k with
  | zero =>
    change ((1 : ℚ) : ℝ) = (↑(0 : ℕ) : ℝ) + 1
    norm_num
  | succ k ih =>
    unfold level at ih ⊢
    rw [Function.iterate_succ_apply']
    change (((((rationals.T^[k] start) : {q : ℚ // 0 < q}).val + 1 : ℚ) : ℝ)) = _
    rw [Rat.cast_add, Rat.cast_one]
    change level rationals start k + 1 = _
    unfold level
    rw [ih, Nat.cast_succ]

/-- Four copies of level one beat seven copies of level zero, but the
comparison reverses at the next step. There is even a positive native join. -/
theorem rational_obstruction :
    (∀ k, level rationals start k < level rationals start (k + 1)) ∧
    ReportedJoin NativeReporting.Jcost (level rationals start) ∧
    ¬ NoReversal (observable rationals) (rationals.T start) start 4 7 ∧
    ¬ Adjacent rationals start ∧
    ¬ (∀ j k, level rationals start (j + 1) / level rationals start j =
      level rationals start (k + 1) / level rationals start k) := by
  have hn : ¬ Adjacent rationals start := by
    rw [adjacent_iff]
    intro h
    have h₀ := h 0 1
    norm_num [rational_levels] at h₀
  refine ⟨fun k => ?_, ⟨0, 1, by decide, by decide, ?_, ?_⟩, ?_, hn,
    fun h => hn ((adjacent_iff _ _).mpr h)⟩
  · simp [rational_levels]
  · norm_num [rational_levels]
  · norm_num [GoldenScaling.joinRatio, rational_levels, NativeReporting.Jcost]
  · intro h
    have bad : (↑(7 : ℕ) : ℝ) * level rationals start 0 <
        (↑(4 : ℕ) : ℝ) * level rationals start 1 →
        (↑(7 : ℕ) : ℝ) * level rationals start 1 ≤
          (↑(4 : ℕ) : ℝ) * level rationals start 2 := h.2
    norm_num [rational_levels] at bad

end

end RecognitionPhysics.Derivation.Foundation.OrbitComparisons
