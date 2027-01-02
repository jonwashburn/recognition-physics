import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoErrorBounds

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoSharedData

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoWeightTotal NeutrinoWeightRange NeutrinoErrorBounds

def Compatible (w : Weights) (ε δ y : ℝ) (d : Gaps) (s : SquaredSpectrum) : Prop :=
  (∀ i, 0 ≤ s i) ∧ |endpointSquared w s - y| ≤ ε ∧
    ∀ i j, |gap s i j - d i j| ≤ δ

theorem twice_error {a b x e : ℝ} (ha : |a - x| ≤ e) (hb : |b - x| ≤ e) :
    |a - b| ≤ 2 * e := by
  rw [abs_le] at *
  constructor <;> linarith

theorem close_of_shared {w : Weights} {ε δ y : ℝ} {d : Gaps} {s t : SquaredSpectrum}
    (hs : Compatible w ε δ y d s) (ht : Compatible w ε δ y d t) :
    CloseReadings w (2 * ε) (2 * δ) s t :=
  ⟨twice_error hs.2.1 ht.2.1, fun i j => twice_error (hs.2.2 i j) (ht.2.2 i j)⟩

theorem half_error {a b e : ℝ} (h : |a - b| ≤ 2 * e) :
    |a - (a + b) / 2| ≤ e ∧ |b - (a + b) / 2| ≤ e := by
  rw [abs_le] at h
  constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- Whenever two spectra can share data, a nonnegative midpoint spectrum can
    itself supply a common center for every reading. -/
theorem shared_center {w : Weights} {ε δ : ℝ} {s t : SquaredSpectrum}
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hc : CloseReadings w (2 * ε) (2 * δ) s t) :
    ∃ z : SquaredSpectrum, (∀ i, 0 ≤ z i) ∧
      Compatible w ε δ (endpointSquared w z) (gap z) s ∧
      Compatible w ε δ (endpointSquared w z) (gap z) t := by
  let z : SquaredSpectrum := fun i => (s i + t i) / 2
  have he : endpointSquared w z = (endpointSquared w s + endpointSquared w t) / 2 := by
    simp only [endpointSquared, z, ← mul_div_assoc, mul_add, ← Finset.sum_div,
      Finset.sum_add_distrib]
  have hg (i j : Fin 3) : gap z i j = (gap s i j + gap t i j) / 2 := by
    unfold gap z
    ring
  refine ⟨z, fun i => div_nonneg (add_nonneg (hs i) (ht i)) (by norm_num), ⟨hs, ?_, ?_⟩, ht, ?_, ?_⟩
  · rw [he]
    exact (half_error hc.1).1
  · intro i j
    rw [hg]
    exact (half_error (hc.2 i j)).1
  · rw [he]
    exact (half_error hc.1).2
  · intro i j
    rw [hg]
    exact (half_error (hc.2 i j)).2

theorem shared_iff (w : Weights) (ε δ : ℝ) (s t : SquaredSpectrum) :
    (∃ y d, Compatible w ε δ y d s ∧ Compatible w ε δ y d t) ↔
    (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ t i) ∧ CloseReadings w (2 * ε) (2 * δ) s t := by
  constructor
  · rintro ⟨y, d, hs, ht⟩
    exact ⟨hs.1, ht.1, close_of_shared hs ht⟩
  · rintro ⟨hs, ht, hc⟩
    obtain ⟨z, _, e⟩ := shared_center hs ht hc
    exact ⟨endpointSquared w z, gap z, e⟩

theorem diameter {w : Weights} (hw : ConvexWeights w) {ε δ y : ℝ}
    {d : Gaps} {s t : SquaredSpectrum} (hs : Compatible w ε δ y d s)
    (ht : Compatible w ε δ y d t) (i : Fin 3) :
    |s i - t i| ≤ 2 * errorBudget w i ε δ ∧
    |masses s i - masses t i| ≤ Real.sqrt (2 * errorBudget w i ε δ) := by
  have he : 2 * errorBudget w i ε δ = errorBudget w i (2 * ε) (2 * δ) := by
    unfold errorBudget
    ring
  rw [he]
  exact ⟨squared_error hw (close_of_shared hs ht) i, mass_error hw hs.1 ht.1 (close_of_shared hs ht) i⟩

theorem sharp_diameter {w : Weights} (hw : ConvexWeights w) {ε δ : ℝ}
    (he : 0 ≤ ε) (hg : 0 ≤ δ) (i : Fin 3) :
    ∃ z s t : SquaredSpectrum, (∀ j, 0 ≤ z j) ∧
      Compatible w ε δ (endpointSquared w z) (gap z) s ∧
      Compatible w ε δ (endpointSquared w z) (gap z) t ∧
      |s i - t i| = 2 * errorBudget w i ε δ ∧
      |masses s i - masses t i| = Real.sqrt (2 * errorBudget w i ε δ) := by
  obtain ⟨s, t, hs, ht, hc, ha, hb⟩ :=
    sharp hw (show 0 ≤ 2 * ε by positivity) (show 0 ≤ 2 * δ by positivity) i
  obtain ⟨z, hz, h1, h2⟩ := shared_center hs ht hc
  have h : 2 * errorBudget w i ε δ = errorBudget w i (2 * ε) (2 * δ) := by
    unfold errorBudget
    ring
  rw [h]
  exact ⟨z, s, t, hz, h1, h2, ha, hb⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoSharedData
