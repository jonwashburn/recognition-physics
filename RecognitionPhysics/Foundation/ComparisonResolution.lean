import RecognitionPhysics.Foundation.ObservableComparisons

namespace RecognitionPhysics.Foundation.ComparisonResolution

open GoldenScaling ObservableComparisons

noncomputable section

theorem grid_separator {N : ℕ} (hN : 0 < N) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : 1 / (N : ℝ) < b - a) :
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (N : ℝ) * a < n ∧ (n : ℝ) < N * b := by
  let n := ⌊(N : ℝ) * a⌋₊ + 1
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have h₁ : (N : ℝ) * a < n := by
    simpa only [n, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((N : ℝ) * a)
  have h₂ : (n : ℝ) < N * b := by
    simp only [n, Nat.cast_add, Nat.cast_one]
    have hf := Nat.floor_le (mul_nonneg hp.le ha)
    nlinarith [(div_lt_iff₀ hp).mp h]
  have h₃ : (n : ℝ) < N := h₂.trans_le (mul_le_of_le_one_right hp.le hb)
  exact ⟨n, Nat.succ_pos _, by exact_mod_cast h₃.le, h₁, h₂⟩

theorem relative_resolution {F : ClosedObservableFramework} {N : ℕ} (hN : 0 < N)
    (h : ObservableComparisons.BoundedComparisons F N) (x e : F.S)
    (hx : F.r x ≤ F.r e) (hy : F.r (F.T x) ≤ F.r (F.T e)) :
    |F.r (F.T x) / F.r (F.T e) - F.r x / F.r e| ≤ 1 / (N : ℝ) := by
  have hp := div_pos (F.r_pos x) (F.r_pos e)
  have hq := div_pos (F.r_pos (F.T x)) (F.r_pos (F.T e))
  have hu := (div_le_one (F.r_pos e)).mpr hx
  have hv := (div_le_one (F.r_pos (F.T e))).mpr hy
  rw [abs_sub_le_iff]
  constructor
  · by_contra! hgap
    obtain ⟨n, hn, hnN, hs, ht⟩ := grid_separator hN hp.le hv hgap
    exact ht.not_ge (((no_reversal_iff F x e N n).mp (h x e N n hN hn le_rfl hnN)).1 hs)
  · by_contra! hgap
    obtain ⟨n, hn, hnN, hs, ht⟩ := grid_separator hN hq.le hu hgap
    exact hs.not_ge (((no_reversal_iff F x e N n).mp (h x e N n hN hn le_rfl hnN)).2 ht)

def step : ℕ → ℕ
  | 0 => 0
  | k + 1 => k + 2

def level (N : ℕ) : ℕ → ℝ
  | 0 => 1 / ((N : ℝ) + 2 / 3)
  | k + 1 => φ ^ k

def framework (N : ℕ) : ClosedObservableFramework where
  S := ℕ
  T := step
  r := level N
  r_pos := by
    have hp : 0 < φ := zero_lt_one.trans phi_gt_one
    rintro (_ | k)
    · simp only [level]
      positivity
    · exact pow_pos hp k
  nontrivial := by
    refine ⟨1, 2, ?_⟩
    simpa [level] using phi_gt_one.ne
  S_countable := ⟨id, Function.surjective_id⟩
  no_continuous_moduli := by
    intro f hf
    exact (not_countable (α := ℝ)) ⟨⟨f, hf⟩⟩
  charge := fun k => if k = 0 then 0 else 1
  charge_conserved := by rintro (_ | k) <;> simp [step]

def action : (ℝ × ℝ) →+ (ℝ × ℝ) :=
  ((AddMonoidHom.mulLeft φ).comp (AddMonoidHom.fst ℝ ℝ)).prod (AddMonoidHom.snd ℝ ℝ)

def reading (N : ℕ) : AdditiveReading (framework N) action where
  reading := fun (k : ℕ) => if k = 0 then (0, level N 0) else (level N k, 0)
  value := AddMonoidHom.fst ℝ ℝ + AddMonoidHom.snd ℝ ℝ
  value_eq := by
    intro k
    change ℕ at k
    cases k <;> simp [framework]
  successor := by
    intro k
    change ℕ at k
    cases k <;> simp [framework, step, action, level, pow_succ, mul_comm]

theorem small_state {N m n : ℕ} (hn : 0 < n) (hmN : m ≤ N) (k : ℕ) :
    (m : ℝ) * level N 0 < n * level N (k + 1) := by
  have hm : (m : ℝ) ≤ N := by exact_mod_cast hmN
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : 1 ≤ φ ^ k := one_le_pow₀ phi_gt_one.le
  rw [level, level, ← mul_div_assoc, mul_one]
  exact lt_of_lt_of_le ((div_lt_one (by positivity)).mpr (by linarith))
    (one_le_mul_of_one_le_of_one_le hn₁ hk)

theorem order_iff (N x e m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmN : m ≤ N) (hnN : n ≤ N) :
    (m : ℝ) * level N x < n * level N e ↔
      (m : ℝ) * level N (step x) < n * level N (step e) := by
  cases x with
  | zero =>
    cases e with
    | zero => rfl
    | succ k => exact iff_of_true (small_state hn hmN k) (small_state hn hmN (k + 1))
  | succ k =>
    cases e with
    | zero => exact iff_of_false (small_state hm hnN k).not_gt (small_state hm hnN (k + 1)).not_gt
    | succ j =>
      have hp := zero_lt_one.trans phi_gt_one
      simp only [step, level, pow_succ, ← mul_assoc, mul_lt_mul_iff_left₀ hp]

theorem bounded_passes (N : ℕ) : ObservableComparisons.BoundedComparisons (framework N) N := by
  intro x e m n hm hn hmN hnN
  exact ⟨fun h => ((order_iff N x e m n hm hn hmN hnN).mp h).le,
    fun h => ((order_iff N e x n m hn hm hnN hmN).mp h).le⟩

theorem next_count_reverses (N : ℕ) :
    level N 1 < ((N : ℝ) + 1) * level N 0 ∧
    ((N : ℝ) + 1) * level N (step 0) < level N (step 1) := by
  have hd : (0 : ℝ) < N + 2 / 3 := by positivity
  have hp : (3 : ℝ) / 2 < φ := by nlinarith [phi_equation, phi_gt_one]
  simp only [step, level, pow_zero, pow_one, ← mul_div_assoc, mul_one]
  constructor
  · rw [lt_div_iff₀ hd]
    linarith
  · apply lt_of_le_of_lt _ hp
    rw [div_le_iff₀ hd]
    linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

theorem first_failure (N : ℕ) :
    ¬ ObservableComparisons.BoundedComparisons (framework N) (N + 1) := by
  intro h
  have hr := (h (0 : ℕ) (1 : ℕ) (N + 1) 1 (Nat.succ_pos N) Nat.one_pos
    le_rfl (by omega)).2
  simp only [framework, one_mul, Nat.cast_add, Nat.cast_one] at hr
  exact (next_count_reverses N).2.not_ge (hr (next_count_reverses N).1)

theorem golden_orbit (N k : ℕ) :
    orbitLevels (framework N) (1 : ℕ) k = φ ^ k := by
  have hi (j : ℕ) : step^[k] (j + 1) = (j + k) + 1 := by
    induction k generalizing j with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      change step^[k] ((j + 1) + 1) = _
      rw [ih]
      omega
  change level N (step^[k] (0 + 1)) = _
  rw [hi, zero_add, level]

theorem reported_join (N : ℕ) :
    ReportedJoin NativeReporting.Jcost (orbitLevels (framework N) (1 : ℕ)) := by
  refine ⟨0, 1, by decide, by decide, ?_, ?_⟩
  · simp only [golden_orbit, pow_zero, pow_one, phi_equation, add_comm]
  · have hp := zero_lt_one.trans phi_gt_one
    have hcost : 0 < (φ + φ⁻¹) / 2 - 1 := by
      field_simp
      nlinarith [sq_pos_of_pos (sub_pos.mpr phi_gt_one)]
    simpa only [joinRatio, Nat.sub_zero, zero_add, golden_orbit, pow_one, pow_zero,
      div_one, NativeReporting.Jcost] using hcost

theorem finite_counterexample (N : ℕ) :
    ∃ (F : ClosedObservableFramework) (base : F.S),
      Nonempty (AdditiveReading F action) ∧
      ObservableComparisons.BoundedComparisons F N ∧
      ¬ ObservableComparisons.BoundedComparisons F (N + 1) ∧
      ReportedJoin NativeReporting.Jcost (orbitLevels F base) ∧
      (∀ k, orbitLevels F base k = φ ^ k) ∧ ¬ Similarity F := by
  refine ⟨framework N, (1 : ℕ), ⟨reading N⟩, bounded_passes N, first_failure N,
    reported_join N, golden_orbit N, ?_⟩
  intro hs
  apply first_failure N
  exact fun x e m n hm hn _ _ => (comparisons_iff_similarity _ e).mpr hs x m n hm hn

end

end RecognitionPhysics.Foundation.ComparisonResolution
