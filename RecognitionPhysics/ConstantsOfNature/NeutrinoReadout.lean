import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

noncomputable section
namespace RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open scoped BigOperators

abbrev SquaredSpectrum := Fin 3 → ℝ
def gap (s : SquaredSpectrum) (i j : Fin 3) : ℝ := s i - s j
def shift (s : SquaredSpectrum) (c : ℝ) : SquaredSpectrum := fun i => s i + c
def endpointSquared (weight : Fin 3 → ℝ) (s : SquaredSpectrum) : ℝ :=
  ∑ i, weight i * s i

theorem gap_shift (s : SquaredSpectrum) (c : ℝ) (i j : Fin 3) :
    gap (shift s c) i j = gap s i j := by
  unfold gap shift
  ring

theorem same_gaps_iff_shift (s t : SquaredSpectrum) :
    (∀ i j, gap t i j = gap s i j) ↔ ∃ c, t = shift s c := by
  constructor
  · intro h
    refine ⟨t 0 - s 0, ?_⟩
    funext i
    have hi := h i 0
    unfold gap at hi
    unfold shift
    linarith
  · rintro ⟨c, rfl⟩
    exact gap_shift s c

theorem endpoint_shift (weight : Fin 3 → ℝ) (s : SquaredSpectrum) (c : ℝ)
    (hw : ∑ i, weight i = 1) :
    endpointSquared weight (shift s c) = endpointSquared weight s + c := by
  simp only [endpointSquared, shift, mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, hw, one_mul]

theorem endpoint_and_gaps_injective (weight : Fin 3 → ℝ)
    (hw : ∑ i, weight i = 1) (s t : SquaredSpectrum)
    (hg : ∀ i j, gap t i j = gap s i j)
    (he : endpointSquared weight t = endpointSquared weight s) : t = s := by
  obtain ⟨c, rfl⟩ := (same_gaps_iff_shift s t).mp hg
  have hc : c = 0 := by
    rw [endpoint_shift weight s c hw] at he
    linarith
  funext i
  simp only [shift, hc, add_zero]

theorem reconstruct (weight : Fin 3 → ℝ) (hw : ∑ i, weight i = 1)
    (s : SquaredSpectrum) (i : Fin 3) :
    s i = endpointSquared weight s + ∑ j, weight j * gap s i j := by
  simp only [endpointSquared, gap, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hw, one_mul]
  ring

end RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
