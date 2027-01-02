import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightTotal

/-! Several exact weighted endpoints must agree on a single nonnegative
minimum. A row with zero weight sum tests consistency but leaves that minimum free. -/

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoWeightTotal

variable {E : Type*}

def spectralFits (d : Gaps) (w : E → Weights) (b : E → ℝ) (s : SquaredSpectrum) : Prop :=
  Matches d s ∧ ∀ k, endpointSquared (w k) s = b k

def fitsMinimum (d : Gaps) (w : E → Weights) (b : E → ℝ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ k, offset d (w k) + total (w k) * a = b k

theorem spectral_criterion (d : Gaps) (w : E → Weights) (b : E → ℝ)
    (s : SquaredSpectrum) :
    spectralFits d w b s ↔ Consistent d ∧ ∃ a, fitsMinimum d w b a ∧ s = ray d a := by
  constructor
  · rintro ⟨h, he⟩
    obtain ⟨hd, ha, hs⟩ := (matches_iff d s).mp h
    refine ⟨hd, minimum s, ⟨ha, fun k => ?_⟩, hs⟩
    rw [← endpoint_ray, ← hs, he]
  · rintro ⟨hd, a, ⟨ha, he⟩, rfl⟩
    exact ⟨matches_ray hd ha, fun k => (endpoint_ray d (w k) a).trans (he k)⟩

theorem spectral_possible (d : Gaps) (w : E → Weights) (b : E → ℝ) :
    (∃ s, spectralFits d w b s) ↔ Consistent d ∧ ∃ a, fitsMinimum d w b a := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨hd, a, ha, _⟩ := (spectral_criterion d w b s).mp hs
    exact ⟨hd, a, ha⟩
  · rintro ⟨hd, a, ha⟩
    exact ⟨_, (spectral_criterion d w b _).mpr ⟨hd, a, ha, rfl⟩⟩

theorem unrestricted_minimum {d : Gaps} {w : E → Weights} {b : E → ℝ}
    (h : ∃ s, spectralFits d w b s) (hz : ∀ k, total (w k) = 0)
    {a : ℝ} (ha : 0 ≤ a) : spectralFits d w b (ray d a) := by
  obtain ⟨hd, c, _, hc⟩ := (spectral_possible d w b).mp h
  refine ⟨matches_ray hd ha, fun k => ?_⟩
  rw [zero_total_blind (hz k)]
  simpa only [hz k, zero_mul, add_zero] using hc k

/-- Any sensitive row gives a single candidate, tested against all the others. -/
theorem spectral_unique_iff (d : Gaps) (w : E → Weights) (b : E → ℝ) :
    (∃! s, spectralFits d w b s) ↔ Consistent d ∧
      ∃ k, total (w k) ≠ 0 ∧ fitsMinimum d w b (inferred d (w k) (b k)) := by
  constructor
  · rintro ⟨s, hs, hu⟩
    have he : ∃ k, total (w k) ≠ 0 := by
      by_contra! hz
      have h (a : ℝ) (ha : 0 ≤ a) := hu _ (unrestricted_minimum ⟨s, hs⟩ hz ha)
      exact zero_ne_one (ray_injective d ((h 0 le_rfl).trans (h 1 zero_le_one).symm))
    obtain ⟨k, hk⟩ := he
    obtain ⟨hd, ha, heq⟩ := (exact_inverse d hk (b k) s).mp ⟨hs.1, hs.2 k⟩
    refine ⟨hd, k, hk, ha, fun j => ?_⟩
    rw [← endpoint_ray, ← heq, hs.2]
  · rintro ⟨hd, k, hk, ha⟩
    exact ⟨_, (spectral_criterion _ _ _ _).mpr ⟨hd, _, ha, rfl⟩,
      fun s hs => ((exact_inverse d hk (b k) s).mp ⟨hs.1, hs.2 k⟩).2.2⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

end
