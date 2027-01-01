import RecognitionPhysics.Foundation.GoldenScaling
import RecognitionPhysics.Foundation.NativeReporting

namespace RecognitionPhysics.Foundation.ObservableComparisons

open GoldenScaling

noncomputable section

def NoReversal (F : ClosedObservableFramework) (x e : F.S) (m n : ℕ) : Prop :=
  ((m : ℝ) * F.r x < n * F.r e → (m : ℝ) * F.r (F.T x) ≤ n * F.r (F.T e)) ∧
  ((n : ℝ) * F.r e < m * F.r x → (n : ℝ) * F.r (F.T e) ≤ m * F.r (F.T x))

def ReferenceComparisons (F : ClosedObservableFramework) (e : F.S) : Prop :=
  ∀ (x : F.S) (m n : ℕ), 0 < m → 0 < n → NoReversal F x e m n

def BoundedComparisons (F : ClosedObservableFramework) (N : ℕ) : Prop :=
  ∀ (x e : F.S) (m n : ℕ), 0 < m → 0 < n → m ≤ N → n ≤ N → NoReversal F x e m n

theorem no_reversal_iff (F : ClosedObservableFramework) (x e : F.S) (m n : ℕ) :
    NoReversal F x e m n ↔
      ((m : ℝ) * (F.r x / F.r e) < n → (m : ℝ) * (F.r (F.T x) / F.r (F.T e)) ≤ n) ∧
      ((n : ℝ) < m * (F.r x / F.r e) → (n : ℝ) ≤ m * (F.r (F.T x) / F.r (F.T e))) := by
  rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (F.r_pos e),
    div_le_iff₀ (F.r_pos (F.T e)), lt_div_iff₀ (F.r_pos e), le_div_iff₀ (F.r_pos (F.T e))]
  rfl

theorem separating_counts {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ (m : ℝ) * a < n ∧ (n : ℝ) < m * b := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hab
  have hq : (0 : ℚ) < q := by exact_mod_cast ha.trans h₁
  have hn : 0 < q.num := Rat.num_pos.mpr hq
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have cast : (q.num.toNat : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  rw [Rat.cast_def] at h₁ h₂
  refine ⟨q.den, q.num.toNat, q.den_pos, by omega, ?_, ?_⟩
  · rw [cast, mul_comm]
    exact (lt_div_iff₀ hd).mp h₁
  · rw [cast, mul_comm]
    exact (div_lt_iff₀ hd).mp h₂

theorem relative_reading (F : ClosedObservableFramework) (e : F.S)
    (h : ReferenceComparisons F e) (x : F.S) :
    F.r (F.T x) / F.r (F.T e) = F.r x / F.r e := by
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨m, n, hm, hn, hs, ht⟩ :=
      separating_counts (div_pos (F.r_pos x) (F.r_pos e)) hlt
    exact ht.not_ge (((no_reversal_iff F x e m n).mp (h x m n hm hn)).1 hs)
  · by_contra! hlt
    obtain ⟨m, n, hm, hn, hs, ht⟩ :=
      separating_counts (div_pos (F.r_pos (F.T x)) (F.r_pos (F.T e))) hlt
    exact hs.not_ge (((no_reversal_iff F x e m n).mp (h x m n hm hn)).2 ht)

theorem comparisons_iff_similarity (F : ClosedObservableFramework) (e : F.S) :
    ReferenceComparisons F e ↔ Similarity F := by
  constructor
  · intro h
    refine ⟨F.r (F.T e) / F.r e, fun x => ?_⟩
    have hc := (div_eq_div_iff (F.r_pos (F.T e)).ne.symm (F.r_pos e).ne.symm).mp
      (relative_reading F e h x)
    rw [div_mul_eq_mul_div, eq_div_iff (F.r_pos e).ne.symm, mul_comm _ (F.r x)]
    exact hc
  · rintro ⟨ρ, hr⟩ x m n _ _
    have hp := similarity_ratio_pos hr e
    unfold NoReversal
    rw [hr, hr, mul_left_comm (m : ℝ) ρ, mul_left_comm (n : ℝ) ρ]
    exact ⟨fun h => (mul_lt_mul_of_pos_left h hp).le,
      fun h => (mul_lt_mul_of_pos_left h hp).le⟩

theorem comparisons_iff_additive_realization (F : ClosedObservableFramework) (e : F.S) :
    ReferenceComparisons F e ↔
      ∃ (A : ℝ →+ ℝ) (R : AdditiveReading F A),
        ∀ x : ℝ, 0 < R.value x → 0 < R.value (A x) := by
  rw [comparisons_iff_similarity]
  constructor
  · rintro ⟨ρ, hr⟩
    let A : ℝ →+ ℝ := AddMonoidHom.mulLeft ρ
    let R : AdditiveReading F A :=
      { reading := F.r, value := AddMonoidHom.id ℝ, value_eq := fun _ => rfl, successor := hr }
    exact ⟨A, R, fun _ hx => mul_pos (similarity_ratio_pos hr e) hx⟩
  · rintro ⟨A, R, hp⟩
    exact similarity_of_additive_reading F e A R hp

def ReportedJoin (cost : ℝ → ℝ) (s : ℕ → ℝ) : Prop :=
  ∃ a b : ℕ, a ≤ b ∧ b < 2 ∧ s 2 = s a + s b ∧ 0 < cost (joinRatio s a b 0)

theorem balanced_report {cost : ℝ → ℝ} {κ : ℝ} (hp : 0 < κ)
    (hr : NativeReporting.ReportsNativeLinear cost κ) : cost 1 = 0 := by
  have h := NativeReporting.meter_eq_jcost hp zero_lt_one zero_lt_one
  have h₁ := hr 1 1 Nat.one_pos Nat.one_pos
  norm_num [NativeReporting.Jcost] at h h₁
  rw [h₁]
  exact h.resolve_left hp.ne.symm

theorem join_is_additive {cost : ℝ → ℝ} {s : ℕ → ℝ}
    (h₀ : cost 1 = 0) (hs : ∀ n, 0 < s n) (hj : ReportedJoin cost s) :
    s 2 = s 1 + s 0 := by
  obtain ⟨a, b, hab, hb, hj, hc⟩ := hj
  have hne : a ≠ b := by
    rintro rfl
    rw [joinRatio_equal s hs, h₀] at hc
    exact lt_irrefl _ hc
  have ha : a = 0 := by omega
  have hb₁ : b = 1 := by omega
  rw [ha, hb₁, add_comm] at hj
  exact hj

theorem reported_join_iff {cost : ℝ → ℝ} {κ : ℝ} (hp : 0 < κ)
    (hr : NativeReporting.ReportsNativeLinear cost κ)
    (hc : ContinuousOn cost (Set.Ioi (0 : ℝ))) {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) :
    ReportedJoin cost s ↔ InitialCostlyJoin s := by
  have he (a b : ℕ) : 0 < cost (joinRatio s a b 0) ↔ 0 < joinCost s a b 0 := by
    have hp₁ : 0 < joinRatio s a b 0 := div_pos (hs _) (hs _)
    have h := NativeReporting.reported_normalized_cost_eq_jcost κ hp cost hr hc _ hp₁
    change 0 < cost (joinRatio s a b 0) ↔ 0 < NativeReporting.Jcost (joinRatio s a b 0)
    rw [← h, mul_pos_iff_of_pos_left (show 0 < κ / 2 by positivity)]
  simp only [ReportedJoin, InitialCostlyJoin, he]

theorem golden_from_reports (F : ClosedObservableFramework) (e base : F.S)
    (hcomp : ReferenceComparisons F e) {cost : ℝ → ℝ} {κ : ℝ} (hp : 0 < κ)
    (hr : NativeReporting.ReportsNativeLinear cost κ)
    (hj : ReportedJoin cost (orbitLevels F base)) :
    ∀ s, F.r (F.T s) = φ * F.r s := by
  obtain ⟨ρ, hu⟩ := (comparisons_iff_similarity F e).mp hcomp
  have hj₁ := join_is_additive (balanced_report hp hr) (orbitLevels_pos F base) hj
  have hpow := similarity_levels_pow hu base
  rw [hpow 2, hpow 1, pow_one, ← add_one_mul] at hj₁
  have hρ := phi_unique_self_similar (similarity_ratio_pos hu base)
    (mul_right_cancel₀ (orbitLevels_pos F base 0).ne.symm hj₁)
  exact hρ ▸ hu

end

end RecognitionPhysics.Foundation.ObservableComparisons
