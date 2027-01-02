import RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
import Mathlib

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapRay

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout

abbrev Gaps := Fin 3 → Fin 3 → ℝ

def Consistent (d : Gaps) : Prop := ∀ i j k, d i j + d j k = d i k

def Matches (d : Gaps) (s : SquaredSpectrum) : Prop :=
  (∀ i, 0 ≤ s i) ∧ ∀ i j, gap s i j = d i j

def minimum (s : SquaredSpectrum) := min (s 0) (min (s 1) (s 2))

theorem minimum_le (s : SquaredSpectrum) (i : Fin 3) : minimum s ≤ s i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem exists_minimum (s : SquaredSpectrum) : ∃ i, s i = minimum s := by
  rcases min_choice (s 0) (min (s 1) (s 2)) with h | h
  · exact ⟨0, h.symm⟩
  · rcases min_choice (s 1) (s 2) with k | k
    · exact ⟨1, (h.trans k).symm⟩
    · exact ⟨2, (h.trans k).symm⟩

def shape (d : Gaps) : SquaredSpectrum := fun i => d i 0 - minimum (fun j => d j 0)

def ray (d : Gaps) (a : ℝ) := shift (shape d) a

theorem shape_nonneg (d : Gaps) (i : Fin 3) : 0 ≤ shape d i :=
  sub_nonneg.mpr (minimum_le (fun j => d j 0) i)

theorem exists_zero (d : Gaps) : ∃ i, shape d i = 0 := by
  obtain ⟨i, h⟩ := exists_minimum (fun j => d j 0)
  exact ⟨i, sub_eq_zero.mpr h⟩

theorem ray_minimum (d : Gaps) (a : ℝ) : minimum (ray d a) = a := by
  obtain ⟨i, hi⟩ := exists_zero d
  obtain ⟨j, hj⟩ := exists_minimum (ray d a)
  apply le_antisymm
  · exact (minimum_le _ i).trans (by simp [ray, shift, hi])
  · rw [← hj]
    exact le_add_of_nonneg_left (shape_nonneg d j)

theorem ray_injective (d : Gaps) : Function.Injective (ray d) := by
  intro a b h
  simpa only [ray_minimum] using congrArg minimum h

theorem shape_gap {d : Gaps} (hd : Consistent d) (i j : Fin 3) :
    gap (shape d) i j = d i j := by
  unfold gap shape
  linarith only [hd i j 0]

theorem matches_ray {d : Gaps} (hd : Consistent d) {a : ℝ} (ha : 0 ≤ a) :
    Matches d (ray d a) :=
  ⟨fun i => add_nonneg (shape_nonneg d i) ha,
   fun i j => (gap_shift (shape d) a i j).trans (shape_gap hd i j)⟩

theorem matches_iff (d : Gaps) (s : SquaredSpectrum) :
    Matches d s ↔ Consistent d ∧ 0 ≤ minimum s ∧ s = ray d (minimum s) := by
  constructor
  · rintro ⟨hn, hg⟩
    have hd : Consistent d := by
      intro i j k
      rw [← hg, ← hg, ← hg]
      unfold gap
      ring
    obtain ⟨j, hj⟩ := exists_minimum s
    have hm : 0 ≤ minimum s := hj ▸ hn j
    have hgap : ∀ i j, gap s i j = gap (shape d) i j :=
      fun i j => (hg i j).trans (shape_gap hd i j).symm
    obtain ⟨a, ha⟩ := (same_gaps_iff_shift (shape d) s).mp hgap
    refine ⟨hd, hm, ?_⟩
    change s = ray d a at ha
    rw [ha, ray_minimum]
  · rintro ⟨hd, ha, he⟩
    exact he.symm ▸ matches_ray hd ha

theorem possible_gaps (d : Gaps) : (∃ s, Matches d s) ↔ Consistent d :=
  ⟨fun ⟨s, h⟩ => ((matches_iff d s).mp h).1,
   fun hd => ⟨ray d 0, matches_ray hd le_rfl⟩⟩

theorem possible_minimum (d : Gaps) (a : ℝ) :
    (∃ s, Matches d s ∧ minimum s = a) ↔ Consistent d ∧ 0 ≤ a := by
  constructor
  · rintro ⟨s, h, rfl⟩
    exact ⟨((matches_iff d s).mp h).1, ((matches_iff d s).mp h).2.1⟩
  · rintro ⟨hd, ha⟩
    exact ⟨ray d a, matches_ray hd ha, ray_minimum d a⟩

def masses (s : SquaredSpectrum) : Fin 3 → ℝ := fun i => Real.sqrt (s i)

theorem masses_iff {s : SquaredSpectrum} (hs : ∀ i, 0 ≤ s i) (m : Fin 3 → ℝ) :
    m = masses s ↔ ∀ i, 0 ≤ m i ∧ m i ^ 2 = s i := by
  constructor
  · rintro rfl i
    exact ⟨Real.sqrt_nonneg _, Real.sq_sqrt (hs i)⟩
  · intro h
    funext i
    rw [masses, ← (h i).2, Real.sqrt_sq (h i).1]

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapRay
