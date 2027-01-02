import RecognitionPhysics.Derivation.Constants.CalibrationTriples

/-! Eliminate a single real variable in a finite list of weak linear
inequalities. A feasible value is unique precisely when two opposite bounds
meet. Zero coefficients and unconstrained directions are allowed. -/

noncomputable section

namespace RecognitionPhysics.Derivation.Constants.JointCalibration

open RSNativeUnits NormalizationCalibration NativeScaleCompatibility

structure Bound where
  coeff : ℝ
  rhs : ℝ

def Bound.holds (b : Bound) (x : ℝ) : Prop := b.coeff * x ≤ b.rhs

def Bound.edge (b : Bound) : ℝ := b.rhs / b.coeff

theorem lower_iff {b : Bound} (hb : b.coeff < 0) {x : ℝ} :
    b.holds x ↔ b.edge ≤ x := by
  rw [Bound.holds, Bound.edge, div_le_iff_of_neg hb, mul_comm]

theorem upper_iff {b : Bound} (hb : 0 < b.coeff) {x : ℝ} :
    b.holds x ↔ x ≤ b.edge := by
  rw [Bound.holds, Bound.edge, le_div_iff₀ hb, mul_comm]

theorem flat_iff {b : Bound} (hb : b.coeff = 0) {x : ℝ} :
    b.holds x ↔ 0 ≤ b.rhs := by
  rw [Bound.holds, hb, zero_mul]

def consistent {ι : Type*} (C : ι → Bound) : Prop :=
  (∀ i, (C i).coeff = 0 → 0 ≤ (C i).rhs) ∧
  ∀ i j, (C i).coeff < 0 → 0 < (C j).coeff → (C i).edge ≤ (C j).edge

def touching {ι : Type*} (C : ι → Bound) : Prop :=
  ∃ i j, (C i).coeff < 0 ∧ 0 < (C j).coeff ∧ (C i).edge = (C j).edge

theorem admissible_iff {ι : Type*} (C : ι → Bound) (x : ℝ) :
    (∀ i, (C i).holds x) ↔
      (∀ i, (C i).coeff = 0 → 0 ≤ (C i).rhs) ∧
      (∀ i, (C i).coeff < 0 → (C i).edge ≤ x) ∧
      (∀ i, 0 < (C i).coeff → x ≤ (C i).edge) := by
  constructor
  · intro h
    exact ⟨fun i hi => (flat_iff hi).mp (h i), fun i hi => (lower_iff hi).mp (h i),
      fun i hi => (upper_iff hi).mp (h i)⟩
  · rintro ⟨hf, hl, hu⟩ i
    rcases lt_trichotomy (C i).coeff 0 with hi | hi | hi
    · exact (lower_iff hi).mpr (hl i hi)
    · exact (flat_iff hi).mpr (hf i hi)
    · exact (upper_iff hi).mpr (hu i hi)

theorem extreme {ι : Type*} [Finite ι] {β : Type*} [LinearOrder β]
    (p : ι → Prop) (f : ι → β) (h : ∃ i, p i) :
    ∃ i, p i ∧ ∀ j, p j → f j ≤ f i := by
  classical
  letI := Fintype.ofFinite ι
  let S := Finset.univ.filter p
  have hm (i : ι) : i ∈ S ↔ p i := by simp [S]
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, hi, hh⟩ := S.exists_max_image f ⟨j, (hm j).mpr hj⟩
  exact ⟨i, (hm i).mp hi, fun k hk => hh k ((hm k).mpr hk)⟩

theorem bounds_iff {ι : Type*} [Finite ι] (C : ι → Bound) :
    (∃ x, ∀ i, (C i).holds x) ↔ consistent C := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hf, hl, hu⟩ := (admissible_iff C x).mp hx
    exact ⟨hf, fun i j hi hj => (hl i hi).trans (hu j hj)⟩
  · rintro ⟨hf, he⟩
    by_cases h : ∃ i, (C i).coeff < 0
    · obtain ⟨i, hi, hm⟩ := extreme (fun i => (C i).coeff < 0)
        (fun i => (C i).edge) h
      exact ⟨_, (admissible_iff C (C i).edge).mpr ⟨hf, hm, fun j hj => he i j hi hj⟩⟩
    · push Not at h
      have hl (x : ℝ) (i : ι) (hi : (C i).coeff < 0) : (C i).edge ≤ x :=
        (not_lt_of_ge (h i) hi).elim
      by_cases k : ∃ i, 0 < (C i).coeff
      · obtain ⟨i, _, hm⟩ := extreme (β := ℝᵒᵈ) (fun i => 0 < (C i).coeff)
          (fun i => (C i).edge) k
        exact ⟨_, (admissible_iff C (C i).edge).mpr ⟨hf, hl _, hm⟩⟩
      · push Not at k
        exact ⟨0, (admissible_iff C 0).mpr
          ⟨hf, hl _, fun i hi => (not_lt_of_ge (k i) hi).elim⟩⟩

theorem bounds_unique_iff {ι : Type*} [Finite ι] (C : ι → Bound) :
    (∃! x, ∀ i, (C i).holds x) ↔ consistent C ∧ touching C := by
  constructor
  · rintro ⟨x, hx, hu⟩
    have hc := (bounds_iff C).mp ⟨x, hx⟩
    obtain ⟨hf, hl, hg⟩ := (admissible_iff C x).mp hx
    have h : ∃ i, (C i).coeff < 0 := by
      by_contra! hn
      have he := hu (x - 1) ((admissible_iff C _).mpr
        ⟨hf, fun i hi => (not_lt_of_ge (hn i) hi).elim, fun i hi => by linarith [hg i hi]⟩)
      linarith
    have k : ∃ i, 0 < (C i).coeff := by
      by_contra! hn
      have he := hu (x + 1) ((admissible_iff C _).mpr
        ⟨hf, fun i hi => by linarith [hl i hi], fun i hi => (not_lt_of_ge (hn i) hi).elim⟩)
      linarith
    obtain ⟨i, hi, hm⟩ := extreme (fun i => (C i).coeff < 0)
      (fun i => (C i).edge) h
    obtain ⟨j, hj, hn⟩ := extreme (β := ℝᵒᵈ) (fun i => 0 < (C i).coeff)
      (fun j => (C j).edge) k
    have he := hu (C i).edge ((admissible_iff C _).mpr ⟨hf, hm, fun u hu => hc.2 i u hi hu⟩)
    have hr := hu (C j).edge ((admissible_iff C _).mpr ⟨hf, fun u hu => hc.2 u j hu hj, hn⟩)
    exact ⟨hc, i, j, hi, hj, he.trans hr.symm⟩
  · rintro ⟨hc, i, j, hi, hj, he⟩
    obtain ⟨x, hx⟩ := (bounds_iff C).mpr hc
    have h (t : ℝ) (ht : ∀ i, (C i).holds t) : t = (C i).edge :=
      le_antisymm (((upper_iff hj).mp (ht j)).trans he.ge) ((lower_iff hi).mp (ht i))
    exact ⟨x, hx, fun y hy => (h y hy).trans (h x hx).symm⟩


end RecognitionPhysics.Derivation.Constants.JointCalibration

end
