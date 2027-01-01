import RecognitionPhysics.Derivation.Foundation.WilsonIntegerConstraintInterpolation

namespace RecognitionPhysics.Derivation.Foundation.WilsonIntegerProjectionNorm
open Matrix Finset Function WilsonWeightedVolumeProjection WilsonWeightedProjectionBounds
  WilsonWeightedMinorExpansion WilsonIntegerConstraintInterpolation
open scoped BigOperators
noncomputable section
variable {m n : ℕ}

theorem selected_square_sum_le (p : Fin n → Fin (m+n)) (hp : Function.Injective p)
    (x : Fin (m+n) → ℝ) : (∑ j, (x (p j))^2) ≤ ∑ i, (x i)^2 := by
  calc
    _ = ∑ i ∈ Finset.univ.image p, (x i)^2 := by
      rw [Finset.sum_image]
      intro a _ b _ hab
      exact hp hab
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg _)

theorem minorProjection_norm_le (A : Matrix (Fin m) (Fin (m+n)) ℤ)
    (J : Matrix (Fin (m+n)) (Fin n) ℝ)
    (hker : ∀ y, A.map (Int.castRingHom ℝ) *ᵥ y = 0 ↔ ∃ c, J *ᵥ c = y)
    (ν : ℝ) (hν : 1 ≤ ν)
    (hcol : ∀ j, (∑ i, ((A i j : ℤ) : ℝ)^2) + 1 ≤ ν^2)
    (p : Fin n → Fin (m+n)) (x : Fin (m+n) → ℝ) :
    ‖(WithLp.toLp 2 (minorProjection J p x) : EuclideanSpace ℝ (Fin (m+n)))‖ ≤
      ((m+n : ℕ) : ℝ) * ν^(m+n) *
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m+n)))‖ := by
  have hv : 0 ≤ ν^(m+n) := pow_nonneg (by linarith) _
  by_cases hd : (J.submatrix p id).det = 0
  · have hi := Matrix.nonsing_inv_apply_not_isUnit (J.submatrix p id)
      (by simpa [isUnit_iff_ne_zero] using hd)
    simp only [minorProjection, minorCoefficients, hi, Matrix.zero_mulVec, Matrix.mulVec_zero]
    simpa using mul_nonneg (mul_nonneg (Nat.cast_nonneg (m+n)) hv)
      (norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m+n))))
  have hp := selected_minor_injective J p hd
  have hs := selected_square_sum_le p hp x
  have hS : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hrow (a : Fin (m+n)) :
      (minorProjection J p x a)^2 ≤ (n : ℝ) * (ν^(m+n))^2 * ∑ i, (x i)^2 := by
    have hb : (∑ j, ((J * (J.submatrix p id)⁻¹) a j)^2) ≤
        (n : ℝ) * (ν^(m+n))^2 := by
      calc
        _ ≤ ∑ _j : Fin n, (ν^(m+n))^2 := by
          apply Finset.sum_le_sum
          intro j _
          have he := interpolation_entry_bound A J hker p hd ν hν hcol a j
          simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hv).mpr he
        _ = _ := by simp
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j => (J * (J.submatrix p id)⁻¹) a j) (fun j => x (p j))
    have he : minorProjection J p x a =
        ∑ j, (J * (J.submatrix p id)⁻¹) a j * x (p j) := by
      simp only [minorProjection, minorCoefficients, Matrix.mulVec_mulVec]
      rfl
    rw [he]
    exact hc.trans (mul_le_mul hb hs (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
  have hsq : (∑ a, (minorProjection J p x a)^2) ≤
      (((m+n : ℕ) : ℝ) * ν^(m+n))^2 * ∑ i, (x i)^2 := by
    calc
      _ ≤ ∑ _a : Fin (m+n), (n : ℝ) * (ν^(m+n))^2 * ∑ i, (x i)^2 :=
        Finset.sum_le_sum (fun a _ => hrow a)
      _ = ((m+n : ℕ) : ℝ) * ((n : ℝ) * (ν^(m+n))^2 * ∑ i, (x i)^2) := by simp
      _ ≤ (((m+n : ℕ) : ℝ) * ν^(m+n))^2 * ∑ i, (x i)^2 := by
        have hnm : (n : ℝ) ≤ ((m+n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left n m
        have h := mul_le_mul_of_nonneg_left hnm
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg (m+n)) (sq_nonneg (ν^(m+n)))) hS)
        nlinarith only [h]
  have hout := EuclideanSpace.norm_sq_eq
    (WithLp.toLp 2 (minorProjection J p x) : EuclideanSpace ℝ (Fin (m+n)))
  have hin := EuclideanSpace.norm_sq_eq
    (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m+n)))
  simp only [Real.norm_eq_abs, sq_abs] at hout hin
  rw [← hout, ← hin] at hsq
  have hnonneg := mul_nonneg (mul_nonneg (Nat.cast_nonneg (m+n)) hv)
    (norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m+n))))
  nlinarith [norm_nonneg (WithLp.toLp 2 (minorProjection J p x) : EuclideanSpace ℝ (Fin (m+n)))]

theorem weightedProjection_norm_le (A : Matrix (Fin m) (Fin (m+n)) ℤ)
    (J : Matrix (Fin (m+n)) (Fin n) ℝ)
    (hker : ∀ y, A.map (Int.castRingHom ℝ) *ᵥ y = 0 ↔ ∃ c, J *ᵥ c = y)
    (ν : ℝ) (hν : 1 ≤ ν)
    (hcol : ∀ j, (∑ i, ((A i j : ℤ) : ℝ)^2) + 1 ≤ ν^2)
    (t : Fin (m+n) → ℝ) (ht : ∀ i, 0 < t i) (hJ : Function.Injective J.mulVec)
    (x : Fin (m+n) → ℝ) :
    ‖(WithLp.toLp 2 (weightedProjection J t x) : EuclideanSpace ℝ (Fin (m+n)))‖ ≤
      ((m+n : ℕ) : ℝ) * ν^(m+n) *
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m+n)))‖ := by
  have hd := ne_of_gt (weightedGram_det_pos J t ht hJ)
  have hw := volumeWeight_nonneg J t (fun i => (ht i).le)
  have he : (WithLp.toLp 2 (weightedProjection J t x) : EuclideanSpace ℝ (Fin (m+n))) =
      ∑ p : Fin n → Fin (m+n), volumeWeight J t p •
        (WithLp.toLp 2 (minorProjection J p x) : EuclideanSpace ℝ (Fin (m+n))) := by
    ext a
    simpa using weightedProjection_volume J t hd x a
  rw [he]
  calc
    _ ≤ ∑ p : Fin n → Fin (m+n), ‖volumeWeight J t p •
        (WithLp.toLp 2 (minorProjection J p x) : EuclideanSpace ℝ (Fin (m+n)))‖ :=
      norm_sum_le _ _
    _ = ∑ p : Fin n → Fin (m+n), volumeWeight J t p *
        ‖(WithLp.toLp 2 (minorProjection J p x) : EuclideanSpace ℝ (Fin (m+n)))‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw _)]
    _ ≤ ∑ p : Fin n → Fin (m+n), volumeWeight J t p *
        (((m+n : ℕ) : ℝ) * ν^(m+n) * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m+n)))‖) := by
      apply Finset.sum_le_sum
      intro p _
      exact mul_le_mul_of_nonneg_left (minorProjection_norm_le A J hker ν hν hcol p x) (hw p)
    _ = _ := by rw [← Finset.sum_mul, volumeWeight_sum J t hd, one_mul]

theorem weightedProjection_norm_le_three (A : Matrix (Fin m) (Fin (m+n)) ℤ)
    (J : Matrix (Fin (m+n)) (Fin n) ℝ)
    (hker : ∀ y, A.map (Int.castRingHom ℝ) *ᵥ y = 0 ↔ ∃ c, J *ᵥ c = y)
    (hcol : ∀ j, (∑ i, ((A i j : ℤ) : ℝ)^2) ≤ 5)
    (t : Fin (m+n) → ℝ) (ht : ∀ i, 0 < t i) (hJ : Function.Injective J.mulVec)
    (x : Fin (m+n) → ℝ) :
    ‖(WithLp.toLp 2 (weightedProjection J t x) : EuclideanSpace ℝ (Fin (m+n)))‖ ≤
      ((m+n : ℕ) : ℝ) * 3^(m+n) *
        ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin (m+n)))‖ := by
  apply weightedProjection_norm_le A J hker 3 (by norm_num) _ t ht hJ x
  intro j
  have h := hcol j
  norm_num at *
  linarith

end
end RecognitionPhysics.Derivation.Foundation.WilsonIntegerProjectionNorm
