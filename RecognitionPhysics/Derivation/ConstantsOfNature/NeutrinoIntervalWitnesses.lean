import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoGapIntervals
import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightRange

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoIntervalWitnesses

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoGapIntervals NeutrinoWeightTotal NeutrinoWeightRange

def pinLow (b : Gaps) (k : Fin 3) (x : ℝ) : SquaredSpectrum :=
  fun i => max (leastSquares b i) (x + b i k)

def pinHigh (b : Gaps) (k : Fin 3) (x : ℝ) : SquaredSpectrum :=
  fun i => x - b k i

theorem pinLow_le {b : Gaps} {s : SquaredSpectrum} (h : Allowed b s) (k : Fin 3) :
    pinLow b k (s k) ≤ s := by
  intro i
  exact max_le (least_le h i) (by linarith only [h.2 i k])

theorem le_pinHigh {b : Gaps} {s : SquaredSpectrum} (h : Allowed b s) (k : Fin 3) :
    s ≤ pinHigh b k (s k) := by
  intro i
  unfold pinHigh
  linarith only [h.2 k i]

theorem pinLow_allowed {b : Gaps} (hb : ClosedBounds b) {k : Fin 3} {x : ℝ}
    (hx : leastSquares b k ≤ x) : Allowed b (pinLow b k x) ∧ pinLow b k x k = x := by
  refine ⟨⟨fun i => (least_allowed hb).1 i |>.trans (le_max_left _ _), ?_⟩, ?_⟩
  · intro i j
    have hl : leastSquares b i ≤ pinLow b k x i := le_max_left _ _
    have hr : x + b i k ≤ pinLow b k x i := le_max_right _ _
    rcases (show pinLow b k x j = leastSquares b j ∨ pinLow b k x j = x + b j k
      from max_choice _ _) with h | h <;> rw [h]
    · linarith only [hl, (least_allowed hb).2 i j]
    · linarith only [hr, hb.2 j i k]
  · rw [pinLow, hb.1, add_zero, max_eq_right hx]

theorem pinHigh_allowed {b : Gaps} (hb : ClosedBounds b) {k : Fin 3} {x : ℝ}
    (hx : leastSquares b k ≤ x) : Allowed b (pinHigh b k x) ∧ pinHigh b k x k = x := by
  refine ⟨⟨fun i => sub_nonneg.mpr ((bound_le b k i).trans hx), ?_⟩, ?_⟩
  · intro i j
    unfold pinHigh
    linarith only [hb.2 i k j]
  · rw [pinHigh, hb.1, sub_zero]

theorem endpoint_mono {w : Weights} (hw : ∀ i, 0 ≤ w i) :
    Monotone (endpointSquared w) := by
  intro s t h
  unfold endpointSquared
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

def blend (s t : SquaredSpectrum) (r : ℝ) : SquaredSpectrum :=
  fun i => (1 - r) * s i + r * t i

theorem blend_allowed {b : Gaps} {s t : SquaredSpectrum}
    (hs : Allowed b s) (ht : Allowed b t) {r : ℝ} (hl : 0 ≤ r) (hu : r ≤ 1) :
    Allowed b (blend s t r) := by
  have hn := sub_nonneg.mpr hu
  constructor
  · exact fun i => add_nonneg (mul_nonneg hn (hs.1 i)) (mul_nonneg hl (ht.1 i))
  · intro i j
    unfold blend
    linarith only [mul_le_mul_of_nonneg_left (hs.2 i j) hn,
      mul_le_mul_of_nonneg_left (ht.2 i j) hl]

theorem interpolate {b : Gaps} {s t : SquaredSpectrum} (hs : Allowed b s)
    (ht : Allowed b t) {k : Fin 3} {x : ℝ} (h1 : s k = x) (h2 : t k = x)
    {w : Weights} {y : ℝ} (hl : endpointSquared w s ≤ y) (hu : y ≤ endpointSquared w t) :
    ∃ p, Allowed b p ∧ p k = x ∧ endpointSquared w p = y := by
  have hc : Continuous (fun r => endpointSquared w (blend s t r)) := by
    unfold endpointSquared blend
    fun_prop
  have e0 : blend s t 0 = s := by funext i; simp [blend]
  have e1 : blend s t 1 = t := by funext i; simp [blend]
  have he : y ∈ Set.Icc (endpointSquared w (blend s t 0)) (endpointSquared w (blend s t 1)) :=
    by rw [e0, e1]; exact ⟨hl, hu⟩
  obtain ⟨r, hr, e⟩ := intermediate_value_Icc zero_le_one hc.continuousOn he
  exact ⟨_, blend_allowed hs ht hr.1 hr.2, by rw [blend, h1, h2]; ring, e⟩

theorem pinned_exact {b : Gaps} (hb : ClosedBounds b) {w : Weights} (hw : ∀ i, 0 ≤ w i)
    (k : Fin 3) (x y : ℝ) :
    (∃ s, Allowed b s ∧ s k = x ∧ endpointSquared w s = y) ↔
      leastSquares b k ≤ x ∧ endpointSquared w (pinLow b k x) ≤ y ∧
        y ≤ endpointSquared w (pinHigh b k x) := by
  constructor
  · rintro ⟨s, hs, rfl, rfl⟩
    exact ⟨least_le hs k, endpoint_mono hw (pinLow_le hs k), endpoint_mono hw (le_pinHigh hs k)⟩
  · rintro ⟨hx, hl, hu⟩
    obtain ⟨hs, h1⟩ := pinLow_allowed hb hx
    obtain ⟨ht, h2⟩ := pinHigh_allowed hb hx
    exact interpolate hs ht h1 h2 hl hu

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoIntervalWitnesses
