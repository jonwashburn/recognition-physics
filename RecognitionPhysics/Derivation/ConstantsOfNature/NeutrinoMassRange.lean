import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapRay

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassRange

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay

/-- A complete description of the allowed spectra, with both endpoints included. -/
def RangeSpec (P : SquaredSpectrum → Prop) (d : Gaps) (A B : ℝ) : Prop :=
  ∀ s, P s ↔ Consistent d ∧ A ≤ minimum s ∧ minimum s ≤ B ∧ s = ray d (minimum s)

variable {P : SquaredSpectrum → Prop} {d : Gaps} {A B : ℝ}

theorem RangeSpec.at_ray (h : RangeSpec P d A B) (a : ℝ) :
    P (ray d a) ↔ Consistent d ∧ A ≤ a ∧ a ≤ B := by
  rw [h, ray_minimum]
  simp only [and_true]

theorem RangeSpec.possible (h : RangeSpec P d A B) :
    (∃ s, P s) ↔ Consistent d ∧ A ≤ B := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hd, hl, hu, _⟩ := (h s).mp hs
    exact ⟨hd, hl.trans hu⟩
  · rintro ⟨hd, hab⟩
    exact ⟨ray d A, (h.at_ray A).mpr ⟨hd, le_rfl, hab⟩⟩

theorem RangeSpec.extrema (h : RangeSpec P d A B) (hne : ∃ s, P s) :
    IsLeast {s | P s} (ray d A) ∧ IsGreatest {s | P s} (ray d B) := by
  obtain ⟨hd, hab⟩ := h.possible.mp hne
  refine ⟨⟨(h.at_ray A).mpr ⟨hd, le_rfl, hab⟩, ?_⟩,
    ⟨(h.at_ray B).mpr ⟨hd, hab, le_rfl⟩, ?_⟩⟩
  · intro s hs
    obtain ⟨_, hl, _, he⟩ := (h s).mp hs
    rw [he]
    exact fun _ => add_le_add_right hl _
  · intro s hs
    obtain ⟨_, _, hu, he⟩ := (h s).mp hs
    rw [he]
    exact fun _ => add_le_add_right hu _

theorem RangeSpec.unique (h : RangeSpec P d A B) :
    (∃! s, P s) ↔ Consistent d ∧ A = B := by
  constructor
  · rintro ⟨s, hs, hu⟩
    obtain ⟨hl, hr⟩ := h.extrema ⟨s, hs⟩
    exact ⟨((h s).mp hs).1, ray_injective d ((hu _ hl.1).trans (hu _ hr.1).symm)⟩
  · rintro ⟨hd, he⟩
    refine ⟨ray d A, (h.at_ray A).mpr ⟨hd, le_rfl, he.le⟩, ?_⟩
    intro s hs
    obtain ⟨_, hl, hr, e⟩ := (h s).mp hs
    exact e.trans (congrArg (ray d) (le_antisymm (hr.trans he.ge) hl))

theorem RangeSpec.coordinate (h : RangeSpec P d A B) (i : Fin 3) (x : ℝ) :
    (∃ s, P s ∧ s i = x) ↔ Consistent d ∧ shape d i + A ≤ x ∧ x ≤ shape d i + B := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨l, u⟩ := h.extrema ⟨s, hs⟩
    exact ⟨((h s).mp hs).1, l.2 hs i, u.2 hs i⟩
  · rintro ⟨hd, hl, hu⟩
    refine ⟨ray d (x - shape d i), (h.at_ray _).mpr ⟨hd, ?_, ?_⟩, ?_⟩
    · linarith only [hl]
    · linarith only [hu]
    · unfold ray shift
      ring

theorem RangeSpec.mass (h : RangeSpec P d A B) (hA : 0 ≤ A) (i : Fin 3) (m : ℝ) :
    (∃ s, P s ∧ masses s i = m) ↔
      Consistent d ∧ 0 ≤ m ∧ shape d i + A ≤ m ^ 2 ∧ m ^ 2 ≤ shape d i + B := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have he := (h.coordinate i (s i)).mp ⟨s, hs, rfl⟩
    have hn : 0 ≤ s i := (add_nonneg (shape_nonneg _ _) hA).trans he.2.1
    rw [masses, Real.sq_sqrt hn]
    exact ⟨he.1, Real.sqrt_nonneg _, he.2⟩
  · rintro ⟨hd, hm, hl, hu⟩
    obtain ⟨s, hs, he⟩ := (h.coordinate i (m ^ 2)).mpr ⟨hd, hl, hu⟩
    exact ⟨s, hs, by rw [masses, he, Real.sqrt_sq hm]⟩

def massSum (s : SquaredSpectrum) := ∑ i, masses s i

theorem massSum_mono : Monotone massSum :=
  fun _ _ h => Finset.sum_le_sum fun i _ => Real.sqrt_le_sqrt (h i)

theorem RangeSpec.massSum_range (h : RangeSpec P d A B) (m : ℝ) :
    (∃ s, P s ∧ massSum s = m) ↔ Consistent d ∧ A ≤ B ∧
      massSum (ray d A) ≤ m ∧ m ≤ massSum (ray d B) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hd, hab⟩ := h.possible.mp ⟨s, hs⟩
    obtain ⟨l, u⟩ := h.extrema ⟨s, hs⟩
    exact ⟨hd, hab, massSum_mono (l.2 hs), massSum_mono (u.2 hs)⟩
  · rintro ⟨hd, hab, hl, hr⟩
    have hc : Continuous (fun a => massSum (ray d a)) := by
      unfold massSum masses ray shift
      fun_prop
    obtain ⟨a, ha, he⟩ := intermediate_value_Icc hab hc.continuousOn
      (show m ∈ Set.Icc _ _ from ⟨hl, hr⟩)
    exact ⟨ray d a, (h.at_ray a).mpr ⟨hd, ha⟩, he⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassRange
