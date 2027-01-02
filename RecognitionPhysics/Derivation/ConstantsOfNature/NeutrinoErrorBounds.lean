import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightRange

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoErrorBounds

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoWeightTotal NeutrinoWeightRange

def errorBudget (w : Weights) (i : Fin 3) (ε δ : ℝ) := ε + (1 - w i) * δ

def CloseReadings (w : Weights) (ε δ : ℝ) (s t : SquaredSpectrum) : Prop :=
  |endpointSquared w s - endpointSquared w t| ≤ ε ∧
    ∀ i j, |gap s i j - gap t i j| ≤ δ

def exceptAt (i : Fin 3) (δ : ℝ) : SquaredSpectrum := fun j => if j = i then 0 else δ

theorem except_endpoint {w : Weights} (hw : total w = 1) (i : Fin 3) (δ : ℝ) :
    endpointSquared w (exceptAt i δ) = (1 - w i) * δ := by
  have he (j : Fin 3) : exceptAt i δ j = δ - (if j = i then δ else 0) := by
    unfold exceptAt
    split_ifs <;> ring
  unfold total at hw
  simp only [endpointSquared, he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    hw, mul_ite, mul_zero]
  simp
  ring

theorem squared_error {w : Weights} (hw : ConvexWeights w) {s t : SquaredSpectrum}
    {ε δ : ℝ} (hc : CloseReadings w ε δ s t) (i : Fin 3) :
    |s i - t i| ≤ errorBudget w i ε δ := by
  have he : s i - t i = endpointSquared w s - endpointSquared w t +
      ∑ j, w j * (gap s i j - gap t i j) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith only [reconstruct w hw.1 s i, reconstruct w hw.1 t i]
  rw [he, errorBudget, ← except_endpoint hw.1 i δ]
  refine (abs_add_le _ _).trans (add_le_add hc.1 ?_)
  unfold endpointSquared
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  rw [abs_mul, abs_of_nonneg (hw.2 j)]
  refine mul_le_mul_of_nonneg_left ?_ (hw.2 j)
  by_cases h : j = i
  · subst j
    simp [exceptAt, gap]
  · simpa only [exceptAt, if_neg h] using hc.2 i j

theorem root_error {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : |x - y| ≤ e) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt e := by
  have le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a - b ≤ e) :
      Real.sqrt a - Real.sqrt b ≤ Real.sqrt e := by
    have he := (abs_nonneg _).trans h
    have hm := mul_nonneg (Real.sqrt_nonneg b) (Real.sqrt_nonneg e)
    nlinarith only [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt he, hm, hab,
      Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_nonneg e]
  obtain ⟨hl, hu⟩ := abs_le.mp h
  exact abs_le.mpr ⟨by linarith only [le y x hy hx (by linarith only [hl])], le x y hx hy hu⟩

theorem mass_error {w : Weights} (hw : ConvexWeights w) {s t : SquaredSpectrum}
    (hs : ∀ j, 0 ≤ s j) (ht : ∀ j, 0 ≤ t j)
    {ε δ : ℝ} (hc : CloseReadings w ε δ s t) (i : Fin 3) :
    |masses s i - masses t i| ≤ Real.sqrt (errorBudget w i ε δ) :=
  root_error (hs i) (ht i) (squared_error hw hc i)

theorem sharp {w : Weights} (hw : ConvexWeights w) {ε δ : ℝ}
    (he : 0 ≤ ε) (hg : 0 ≤ δ) (i : Fin 3) :
    ∃ s t, (∀ j, 0 ≤ s j) ∧ (∀ j, 0 ≤ t j) ∧ CloseReadings w ε δ s t ∧
      |s i - t i| = errorBudget w i ε δ ∧
      |masses s i - masses t i| = Real.sqrt (errorBudget w i ε δ) := by
  let s := exceptAt i δ
  let t : SquaredSpectrum := fun _ => errorBudget w i ε δ
  have hs (j : Fin 3) : 0 ≤ s j := by
    unfold s exceptAt
    split_ifs
    · exact le_rfl
    · exact hg
  have hn : 0 ≤ errorBudget w i ε δ := by
    rw [errorBudget, ← except_endpoint hw.1 i δ]
    unfold endpointSquared
    exact add_nonneg he (Finset.sum_nonneg fun j _ => mul_nonneg (hw.2 j) (hs j))
  have ht : endpointSquared w t = errorBudget w i ε δ := by
    rw [endpointSquared, show t = fun _ => errorBudget w i ε δ from rfl,
      ← Finset.sum_mul, ← total, hw.1, one_mul]
  have hi : s i = 0 := by simp [s, exceptAt]
  refine ⟨s, t, hs, fun _ => hn, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [ht, show s = exceptAt i δ from rfl, except_endpoint hw.1, errorBudget,
      show (1 - w i) * δ - (ε + (1 - w i) * δ) = -ε by ring, abs_neg, abs_of_nonneg he]
  · intro j k
    simp only [gap, t, sub_self, sub_zero, s, exceptAt]
    split_ifs <;> simp [abs_of_nonneg hg, hg]
  · rw [hi, zero_sub, abs_neg]
    exact abs_of_nonneg hn
  · simp only [masses, hi, Real.sqrt_zero, zero_sub, abs_neg]
    exact abs_of_nonneg (Real.sqrt_nonneg _)

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoErrorBounds
