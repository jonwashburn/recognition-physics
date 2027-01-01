import RecognitionPhysics.Derivation.Foundation.NativePhotonCausalLimit

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSpacetimeCovariance

open NativePhotonDispersion NativePhotonCausalLimit
open scoped BigOperators

noncomputable section

theorem coord_abs_le_radius (p : Momentum) (j : Fin 3) : |p j| ≤ radius p := by
  have hsq : (p j) ^ 2 ≤ radius p ^ 2 := by
    rw [radius_sq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (p i)) (Finset.mem_univ j)
  nlinarith [radius_nonneg p, abs_nonneg (p j), sq_abs (p j)]

theorem abs_sinh_le_cosh (η : ℝ) : |Real.sinh η| ≤ Real.cosh η := by
  nlinarith [Real.cosh_sq η, Real.cosh_pos η,
    abs_nonneg (Real.sinh η), sq_abs (Real.sinh η)]

def momentumBoost (η : ℝ) (p : Momentum) : Momentum :=
  ![p 0, p 1, Real.cosh η * p 2 - Real.sinh η * radius p]

def boostedEnergy (η : ℝ) (p : Momentum) : ℝ :=
  Real.cosh η * radius p - Real.sinh η * p 2

theorem boostedEnergy_nonneg (η : ℝ) (p : Momentum) : 0 ≤ boostedEnergy η p := by
  have hc := coord_abs_le_radius p 2
  have hs := abs_sinh_le_cosh η
  have hz : Real.sinh η * p 2 ≤ |Real.sinh η| * radius p := by
    calc
      _ ≤ |Real.sinh η * p 2| := le_abs_self _
      _ = |Real.sinh η| * |p 2| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hm := mul_le_mul_of_nonneg_right hs (radius_nonneg p)
  unfold boostedEnergy
  linarith

theorem radius_momentumBoost (η : ℝ) (p : Momentum) :
    radius (momentumBoost η p) = boostedEnergy η p := by
  have hr : radius p ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [radius_sq, Fin.sum_univ_three]
  have he : radius (momentumBoost η p) ^ 2 = boostedEnergy η p ^ 2 := by
    rw [radius_sq, Fin.sum_univ_three]
    change p 0 ^ 2 + p 1 ^ 2 + (Real.cosh η * p 2 - Real.sinh η * radius p) ^ 2 =
      (Real.cosh η * radius p - Real.sinh η * p 2) ^ 2
    calc
      _ = (radius p ^ 2 - p 2 ^ 2) +
          (Real.cosh η * p 2 - Real.sinh η * radius p) ^ 2 := by rw [hr]; ring
      _ = (Real.cosh η * radius p - Real.sinh η * p 2) ^ 2 +
          (1 - (Real.cosh η ^ 2 - Real.sinh η ^ 2)) *
            (radius p ^ 2 - p 2 ^ 2) := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq]; ring
  nlinarith [radius_nonneg (momentumBoost η p), boostedEnergy_nonneg η p]

theorem momentumBoost_comp (η θ : ℝ) (p : Momentum) :
    momentumBoost η (momentumBoost θ p) = momentumBoost (η + θ) p := by
  funext j
  fin_cases j
  · simp [momentumBoost]
  · simp [momentumBoost]
  · change Real.cosh η * (Real.cosh θ * p 2 - Real.sinh θ * radius p) -
        Real.sinh η * radius (momentumBoost θ p) =
      Real.cosh (η + θ) * p 2 - Real.sinh (η + θ) * radius p
    rw [radius_momentumBoost]
    simp only [boostedEnergy, Real.cosh_add, Real.sinh_add]
    ring

theorem momentumBoost_zero (p : Momentum) : momentumBoost 0 p = p := by
  funext j
  fin_cases j <;> simp [momentumBoost]

theorem momentumBoost_inverse (η : ℝ) (p : Momentum) :
    momentumBoost (-η) (momentumBoost η p) = p := by
  rw [momentumBoost_comp, neg_add_cancel, momentumBoost_zero]

theorem radius_momentumBoost_le (η : ℝ) (p : Momentum) :
    radius (momentumBoost η p) ≤ Real.exp |η| * radius p := by
  rw [radius_momentumBoost, boostedEnergy]
  have hz : -(Real.sinh η * p 2) ≤ |Real.sinh η| * radius p := by
    calc
      _ ≤ |Real.sinh η * p 2| := neg_le_abs _
      _ = |Real.sinh η| * |p 2| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (coord_abs_le_radius p 2) (abs_nonneg _)
  have he : Real.cosh η + |Real.sinh η| = Real.exp |η| := by
    rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_add_sinh]
  rw [← he]
  nlinarith

def eventTime (η t : ℝ) (x : Momentum) : ℝ := Real.cosh η * t + Real.sinh η * x 2

def eventSpace (η t : ℝ) (x : Momentum) : Momentum :=
  ![x 0, x 1, Real.cosh η * x 2 + Real.sinh η * t]

theorem event_preserves_interval (η t : ℝ) (x : Momentum) :
    eventTime η t x ^ 2 - radius (eventSpace η t x) ^ 2 =
      t ^ 2 - radius x ^ 2 := by
  simp only [radius_sq, Fin.sum_univ_three]
  change (Real.cosh η * t + Real.sinh η * x 2) ^ 2 -
      (x 0 ^ 2 + x 1 ^ 2 + (Real.cosh η * x 2 + Real.sinh η * t) ^ 2) =
    t ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
  calc
    _ = (Real.cosh η ^ 2 - Real.sinh η ^ 2) * (t ^ 2 - x 2 ^ 2) -
        x 0 ^ 2 - x 1 ^ 2 := by ring
    _ = _ := by rw [Real.cosh_sq_sub_sinh_sq]; ring

def pairing (t : ℝ) (x p : Momentum) : ℝ := (∑ j, x j * p j) - t * radius p

theorem pairing_boost (η t : ℝ) (x p : Momentum) :
    pairing t x (momentumBoost η p) =
      pairing (eventTime η t x) (eventSpace η t x) p := by
  unfold pairing
  rw [radius_momentumBoost]
  simp only [Fin.sum_univ_three]
  change x 0 * p 0 + x 1 * p 1 +
      x 2 * (Real.cosh η * p 2 - Real.sinh η * radius p) -
      t * (Real.cosh η * radius p - Real.sinh η * p 2) =
    x 0 * p 0 + x 1 * p 1 +
      (Real.cosh η * x 2 + Real.sinh η * t) * p 2 -
      (Real.cosh η * t + Real.sinh η * x 2) * radius p
  ring

def normalizedNativeFrequency (a : ℝ) (p : Momentum) : ℝ :=
  frequency (1 / a) (fun j => a * p j)

theorem normalizedNativeFrequency_error {a : ℝ} (ha : 0 < a) (p : Momentum) :
    0 ≤ radius p - normalizedNativeFrequency a p ∧
    radius p - normalizedNativeFrequency a p ≤ a ^ 2 * radius p ^ 3 / 8 := by
  have h := angularFrequency_error ha.le
    (show 0 ≤ 1 / a by positivity) (show (0 : ℝ) < 1 by norm_num) p
  have hs : limitingSpeed a (1 / a) 1 = 1 := by
    unfold limitingSpeed
    field_simp
  simpa only [hs, one_mul, angularFrequency, div_one, normalizedNativeFrequency] using h

def continuumPhase (t : ℝ) (x p : Momentum) : ℂ :=
  Complex.exp (Complex.I * (pairing t x p : ℂ))

def nativePhase (a t : ℝ) (x p : Momentum) : ℂ :=
  Complex.exp (Complex.I * (((∑ j, x j * p j) -
    t * normalizedNativeFrequency a p : ℝ) : ℂ))

theorem continuumPhase_boost (η t : ℝ) (x p : Momentum) :
    continuumPhase t x (momentumBoost η p) =
      continuumPhase (eventTime η t x) (eventSpace η t x) p := by
  rw [continuumPhase, pairing_boost]
  rfl

theorem nativePhase_error {a : ℝ} (ha : 0 < a) (t : ℝ) (x p : Momentum) :
    ‖nativePhase a t x p - continuumPhase t x p‖ ≤
      |t| * a ^ 2 * radius p ^ 3 / 8 := by
  obtain ⟨hl, hu⟩ := normalizedNativeFrequency_error ha p
  have h := exp_phase_lipschitz
    ((∑ j, x j * p j) - t * normalizedNativeFrequency a p) (pairing t x p)
  have he : ((∑ j, x j * p j) - t * normalizedNativeFrequency a p) -
      pairing t x p = t * (radius p - normalizedNativeFrequency a p) := by
    unfold pairing
    ring
  rw [he, abs_mul, abs_of_nonneg hl] at h
  change ‖nativePhase a t x p - continuumPhase t x p‖ ≤ _ at h
  calc
    _ ≤ _ := h
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg t)]

theorem nativePhase_boost_error {a : ℝ} (ha : 0 < a)
    (η t : ℝ) (x p : Momentum) :
    ‖nativePhase a t x (momentumBoost η p) -
      nativePhase a (eventTime η t x) (eventSpace η t x) p‖ ≤
      a ^ 2 / 8 * (|t| * radius (momentumBoost η p) ^ 3 +
        |eventTime η t x| * radius p ^ 3) := by
  calc
    _ ≤ ‖nativePhase a t x (momentumBoost η p) -
          continuumPhase t x (momentumBoost η p)‖ +
        ‖continuumPhase t x (momentumBoost η p) -
          nativePhase a (eventTime η t x) (eventSpace η t x) p‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ |t| * a ^ 2 * radius (momentumBoost η p) ^ 3 / 8 +
        |eventTime η t x| * a ^ 2 * radius p ^ 3 / 8 := by
      apply add_le_add (nativePhase_error ha t x (momentumBoost η p))
      rw [continuumPhase_boost, norm_sub_rev]
      exact nativePhase_error ha _ _ p
    _ = _ := by ring

theorem nativePhase_boost_error_on_band {a K : ℝ} (ha : 0 < a)
    (η t : ℝ) (x p : Momentum) (hp : radius p ≤ K) :
    ‖nativePhase a t x (momentumBoost η p) -
      nativePhase a (eventTime η t x) (eventSpace η t x) p‖ ≤
      a ^ 2 / 8 * (|t| * (Real.exp |η| * K) ^ 3 +
        |eventTime η t x| * K ^ 3) := by
  have hK : 0 ≤ K := (radius_nonneg p).trans hp
  have hb : radius (momentumBoost η p) ≤ Real.exp |η| * K :=
    (radius_momentumBoost_le η p).trans
      (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
  have hb3 := pow_le_pow_left₀ (radius_nonneg (momentumBoost η p)) hb 3
  have hp3 := pow_le_pow_left₀ (radius_nonneg p) hp 3
  apply (nativePhase_boost_error ha η t x p).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hb3 (abs_nonneg t))
      (mul_le_mul_of_nonneg_left hp3 (abs_nonneg _))) (by positivity)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonSpacetimeCovariance
