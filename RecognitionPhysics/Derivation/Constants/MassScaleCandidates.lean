import RecognitionPhysics.Derivation.Constants.MassCalibrationIdentity

/-!
# Reducing the common-scale question to four candidates

On a positive scale interval, move any feasible triple down until the interval
endpoint or one of the three lower error bounds becomes tight. In the latter
case a common integer shift of all three powers moves that boundary point to
the first one of its kind above the interval floor.
-/

namespace RecognitionPhysics.Derivation.Constants.MassScaleCandidates

noncomputable section

open RSNativeUnits NativeScaleCompatibility MassCalibrationRatios MassShape

def Hit (z c t : ℝ) := ∃ n : ℤ, Band t (z * c * phi ^ n)

def AtScale (z t : ℝ) := Hit z 1 t ∧ Hit z protonFactor t ∧ Hit z muonFactor t

theorem proton_pos : 0 < protonFactor := zero_lt_one.trans order.2.2

theorem calibrated (a : ExternalCalibration) (t : ℝ) :
    (∃ e p m, CalibratedFit a e p m t) ↔ AtScale (origin a) t := by
  simp only [coordinates, AtScale, Hit, mul_one]
  constructor
  · rintro ⟨e, p, m, he, hp, hm⟩
    exact ⟨⟨_, he⟩, ⟨_, hp⟩, ⟨_, hm⟩⟩
  · rintro ⟨⟨i, he⟩, ⟨j, hp⟩, ⟨k, hm⟩⟩
    exact ⟨i - 106, j - 90, k - 95, by simpa only [sub_add_cancel] using And.intro he (And.intro hp hm)⟩

def first (L x : ℝ) : ℤ := ⌈Real.log (L / x) / Real.log phi⌉

theorem first_le {L x : ℝ} (hl : 0 < L) (hx : 0 < x) (n : ℤ) :
    first L x ≤ n ↔ L ≤ x * phi ^ n := by
  rw [first, Int.ceil_le, div_le_iff₀ (Real.log_pos one_lt_phi), ← Real.log_zpow,
    Real.log_le_log_iff (div_pos hl hx) (zpow_pos phi_pos _), div_le_iff₀ hx, mul_comm x]

def rise (L x : ℝ) := x * phi ^ first L x

theorem rise_ge {L x : ℝ} (hl : 0 < L) (hx : 0 < x) : L ≤ rise L x :=
  (first_le hl hx _).mp le_rfl

theorem rise_min {L x : ℝ} (hl : 0 < L) (hx : 0 < x) {n : ℤ} (h : L ≤ x * phi ^ n) :
    rise L x ≤ x * phi ^ n :=
  mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_lt_phi.le ((first_le hl hx n).mpr h)) hx.le

/-- For a relative tolerance below one, just the first eligible power needs checking. -/
theorem hit_iff {z c t : ℝ} (hz : 0 < z) (hc : 0 < c) (ht : t < 1) :
    Hit z c t ↔ rise (1 - t) (z * c) ≤ 1 + t := by
  have hl := sub_pos.mpr ht
  have hx := mul_pos hz hc
  constructor
  · rintro ⟨n, h⟩
    obtain ⟨ha,hb⟩ := band_iff.mp h
    exact (rise_min hl hx ha).trans hb
  · intro h
    exact ⟨first (1 - t) (z * c), band_iff.mpr ⟨rise_ge hl hx, h⟩⟩

theorem large_hit {z c t : ℝ} (hz : 0 < z) (hc : 0 < c) (ht : 1 ≤ t) : Hit z c t := by
  have hu : 0 < 1 + t := by linarith
  have hx := mul_pos hz hc
  refine ⟨-first (z * c) (1 + t), band_iff.mpr ⟨?_, ?_⟩⟩
  · exact (sub_nonpos.mpr ht).trans (mul_pos hx (zpow_pos phi_pos _)).le
  · rw [zpow_neg, ← div_eq_mul_inv, div_le_iff₀ (zpow_pos phi_pos _)]
    exact rise_ge hx hu

theorem large {z t : ℝ} (hz : 0 < z) (ht : 1 ≤ t) : AtScale z t :=
  ⟨large_hit hz one_pos ht, large_hit hz proton_pos ht, large_hit hz order.1 ht⟩

theorem shift {x c t : ℝ} {n : ℤ} (h : Hit (x * phi ^ n) c t) (k : ℤ) :
    Hit (x * phi ^ k) c t := by
  obtain ⟨j, hj⟩ := h
  refine ⟨n - k + j, ?_⟩
  have he : x * phi ^ k * c * phi ^ (n - k + j) = x * phi ^ n * c * phi ^ j := by
    rw [mul_right_comm x _ c, mul_assoc, ← zpow_add₀ phi_ne_zero,
      show k + (n - k + j) = n + j by omega, zpow_add₀ phi_ne_zero]
    ring
  rwa [he]

theorem first_boundary {A B x t : ℝ} {n : ℤ} (ha : 0 < A) (hx : 0 < x)
    (h₁ : A ≤ x * phi ^ n) (h₂ : x * phi ^ n ≤ B) (hf : AtScale (x * phi ^ n) t) :
    rise A x ≤ B ∧ AtScale (rise A x) t :=
  ⟨(rise_min ha hx h₁).trans h₂, shift hf.1 _, shift hf.2.1 _, shift hf.2.2 _⟩

def boundary (t c : ℝ) (n : ℤ) := (1 - t) / c * phi ^ (-n)

theorem tighten {z c t : ℝ} {n : ℤ} (hc : 0 < c) (h : Band t (z * c * phi ^ n)) :
    boundary t c n ≤ z ∧ ∀ y, boundary t c n ≤ y → y ≤ z → Hit y c t := by
  have low (a : ℝ) : boundary t c n ≤ a ↔ 1 - t ≤ a * c * phi ^ n := by
    rw [boundary, zpow_neg, ← div_eq_mul_inv, div_le_iff₀ (zpow_pos phi_pos _),
      div_le_iff₀ hc, mul_right_comm a]
  obtain ⟨hl, hu⟩ := band_iff.mp h
  refine ⟨(low _).mpr hl, fun y hy hz => ⟨n, band_iff.mpr ⟨(low _).mp hy, ?_⟩⟩⟩
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hc.le)
    (zpow_pos phi_pos n).le).trans hu

def Check (B z t : ℝ) : Prop :=
  z ≤ B ∧ rise (1 - t) z ≤ 1 + t ∧ rise (1 - t) (z * protonFactor) ≤ 1 + t ∧
    rise (1 - t) (z * muonFactor) ≤ 1 + t

theorem check_iff {z t : ℝ} (hz : 0 < z) (ht : t < 1) (B : ℝ) :
    Check B z t ↔ z ≤ B ∧ AtScale z t := by
  rw [AtScale, hit_iff hz one_pos ht, hit_iff hz proton_pos ht, hit_iff hz order.1 ht, mul_one]
  rfl

def Four (A B t : ℝ) : Prop :=
  Check B A t ∨ Check B (rise A ((1 - t) / 1)) t ∨
  Check B (rise A ((1 - t) / protonFactor)) t ∨
  Check B (rise A ((1 - t) / muonFactor)) t

theorem four_iff {A B t : ℝ} (ha : 0 < A) (ht : t < 1) :
    (∃ z, A ≤ z ∧ z ≤ B ∧ AtScale z t) ↔ Four A B t := by
  have hp {c : ℝ} (hc : 0 < c) := div_pos (sub_pos.mpr ht) hc
  have hlo {c : ℝ} (hc : 0 < c) := rise_ge ha (hp hc)
  have hb {c : ℝ} (hc : 0 < c) {n : ℤ} (h₁ : A ≤ boundary t c n)
      (h₂ : boundary t c n ≤ B) (hf : AtScale (boundary t c n) t) :
      Check B (rise A ((1 - t) / c)) t :=
    (check_iff (ha.trans_le (hlo hc)) ht _).mpr (first_boundary ha (hp hc) h₁ h₂ hf)
  constructor
  · rintro ⟨z, hza, hzb, ⟨i, he⟩, ⟨j, hpr⟩, ⟨k, hm⟩⟩
    obtain ⟨le₁, h₁⟩ := tighten one_pos he
    obtain ⟨le₂, h₂⟩ := tighten proton_pos hpr
    obtain ⟨le₃, h₃⟩ := tighten order.1 hm
    let y := max A (max (boundary t 1 i) (max (boundary t protonFactor j)
      (boundary t muonFactor k)))
    have hz : y ≤ z := max_le hza (max_le le₁ (max_le le₂ le₃))
    have hy : A ≤ y := le_max_left _ _
    have hm₁ : boundary t 1 i ≤ y := (le_max_left _ _).trans (le_max_right _ _)
    have hm₂ : max (boundary t protonFactor j) (boundary t muonFactor k) ≤ y :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hits : AtScale y t := ⟨h₁ _ hm₁ hz, h₂ _ ((le_max_left _ _).trans hm₂) hz,
      h₃ _ ((le_max_right _ _).trans hm₂) hz⟩
    have hby := hz.trans hzb
    have ha₀ : y = A ∨ y = boundary t 1 i ∨ y = boundary t protonFactor j ∨
        y = boundary t muonFactor k := by
      unfold y
      rcases max_choice (boundary t protonFactor j) (boundary t muonFactor k) with h|h <;>
        rw [h] <;> rcases max_choice (boundary t 1 i) _ with e|e <;>
        rw [e] <;> rcases max_choice A _ with f|f <;> rw [f] <;> simp
    rcases ha₀ with e|e|e|e <;> rw [e] at hy hits hby
    · exact Or.inl ((check_iff ha ht _).mpr ⟨hby,hits⟩)
    · exact Or.inr (Or.inl (hb one_pos hy hby hits))
    · exact Or.inr (Or.inr (Or.inl (hb proton_pos hy hby hits)))
    · exact Or.inr (Or.inr (Or.inr (hb order.1 hy hby hits)))
  · have h {z : ℝ} (hz : A ≤ z) (hc : Check B z t) : ∃ w, A ≤ w ∧ w ≤ B ∧ AtScale w t :=
      ⟨z, hz, (check_iff (ha.trans_le hz) ht B).mp hc⟩
    rintro (e|e|e|e)
    · exact h le_rfl e
    · exact h (hlo one_pos) e
    · exact h (hlo proton_pos) e
    · exact h (hlo order.1) e

end
end RecognitionPhysics.Derivation.Constants.MassScaleCandidates
