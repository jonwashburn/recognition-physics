import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassRegion
import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoFeasibility

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassSystem

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoGapIntervals NeutrinoWeightTotal NeutrinoFeasibility
open NeutrinoMassCandidates NeutrinoMassRegion

abbrev Rows := (Fin 3 × Fin 3) ⊕ Bool ⊕ Fin 3

def coord (i : Fin 3) : SquaredSpectrum →ₗ[ℝ] ℝ := LinearMap.proj i

def weighted (w : Weights) : SquaredSpectrum →ₗ[ℝ] ℝ := ∑ j, w j • coord j

theorem weighted_apply (w : Weights) (s : SquaredSpectrum) :
    weighted w s = endpointSquared w s := by
  simp only [weighted, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- A redundant bound at nonzero response. When the total is zero, this bound
    includes every feasible spectrum translated down to lightest mass zero. -/
def cap (l u : Gaps) (w : Weights) (L U : ℝ) (i : Fin 3) :=
  if total w = 0 then ∑ j, |u i j|
  else (|L| + |U| + ∑ j, |w j| * (|l i j| + |u i j|)) / |total w|

def system (l u : Gaps) (w : Weights) (L U : ℝ) : Constraints Rows
  | .inl (i, j) => (coord i - coord j, bounds l u i j)
  | .inr (.inl false) => (weighted w, L)
  | .inr (.inl true) => (-weighted w, -U)
  | .inr (.inr i) => (-coord i, -cap l u w L U i)

theorem system_iff (l u : Gaps) (w : Weights) (L U : ℝ) (s : SquaredSpectrum) :
    s ∈ region (system l u w L U) ↔ Joint l u w L U s ∧ s ≤ cap l u w L U := by
  constructor
  · rintro ⟨hn, h⟩
    have hl : L ≤ weighted w s := h (.inr (.inl false))
    have hu : -U ≤ -(weighted w s) := h (.inr (.inl true))
    rw [weighted_apply] at hl hu
    refine ⟨⟨hn, (between_iff _ _ _).mpr (fun i j => h (.inl (i, j))), hl, neg_le_neg_iff.mp hu⟩,
      fun i => ?_⟩
    exact neg_le_neg_iff.mp (h (.inr (.inr i)))
  · rintro ⟨⟨hn, hg, hl, hu⟩, hc⟩
    rw [← weighted_apply] at hl hu
    refine ⟨hn, ?_⟩
    rintro (⟨i, j⟩ | (a | i))
    · exact (between_iff _ _ _).mp hg i j
    · cases a
      · exact hl
      · exact neg_le_neg hu
    · exact neg_le_neg (hc i)

theorem system_compact (l u : Gaps) (w : Weights) (L U : ℝ) :
    IsCompact (region (system l u w L U)) := by
  refine (isCompact_Icc (a := (0 : SquaredSpectrum)) (b := cap l u w L U)).of_isClosed_subset
    (region_closed _) ?_
  intro s hs
  exact ⟨hs.1, ((system_iff _ _ _ _ _ s).mp hs).2⟩

theorem response_identity (s : SquaredSpectrum) (w : Weights) (i : Fin 3) :
    total w * s i = endpointSquared w s + ∑ j, w j * gap s i j := by
  simp only [endpointSquared, total, gap, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

theorem abs_bound {x a b : ℝ} (hl : a ≤ x) (hu : x ≤ b) : |x| ≤ |a| + |b| := by
  rw [abs_le]
  constructor
  · linarith only [hl, neg_le_abs a, abs_nonneg b]
  · linarith only [hu, le_abs_self b, abs_nonneg a]

theorem response_cap {l u : Gaps} {w : Weights} {L U : ℝ} {s : SquaredSpectrum}
    (hw : total w ≠ 0) (hs : Joint l u w L U s) : s ≤ cap l u w L U := by
  intro i
  rw [cap, if_neg hw, le_div_iff₀ (abs_pos.mpr hw), mul_comm,
    ← abs_of_nonneg (hs.1 i), ← abs_mul, response_identity]
  refine (abs_add_le _ _).trans (add_le_add (abs_bound hs.2.2.1 hs.2.2.2) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_bound (hs.2.1 i j).1 (hs.2.1 i j).2) (abs_nonneg _)

theorem translated {l u : Gaps} {w : Weights} {L U a : ℝ} {s : SquaredSpectrum}
    (hw : total w = 0) (hs : Joint l u w L U s) (ha : ∀ i, 0 ≤ s i + a) :
    Joint l u w L U (shift s a) := by
  refine ⟨ha, fun i j => ?_, ?_⟩
  · rw [gap_shift]
    exact hs.2.1 i j
  · rw [endpoint_shift_total, hw, zero_mul, add_zero]
    exact hs.2.2

theorem translate_down {l u : Gaps} {w : Weights} {L U : ℝ} {s : SquaredSpectrum}
    (hw : total w = 0) (hs : Joint l u w L U s) :
    shift s (-minimum s) ∈ region (system l u w L U) ∧ shift s (-minimum s) ≤ s := by
  obtain ⟨j, hj⟩ := exists_minimum s
  have hn : 0 ≤ minimum s := hj ▸ hs.1 j
  rw [system_iff]
  refine ⟨⟨translated hw hs (fun i => by linarith only [minimum_le s i]), ?_⟩,
    fun i => by unfold shift; linarith only [hn]⟩
  intro i
  rw [cap, if_pos hw, shift, ← hj, ← sub_eq_add_neg]
  exact ((hs.2.1 i j).2.trans (le_abs_self _)).trans
    (Finset.single_le_sum (fun k _ => abs_nonneg (u i k)) (Finset.mem_univ j))

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassSystem
