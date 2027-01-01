import RecognitionPhysics.Derivation.Foundation.WilsonWeightedAdjugateExpansion
import RecognitionPhysics.Derivation.Foundation.WilsonIntegerCircuitSourceRatio

namespace RecognitionPhysics.Derivation.Foundation.WilsonWeightedCovarianceExpansion
open Matrix Finset WilsonWeightedMinorExpansion WilsonWeightedAdjugateExpansion
open WilsonIntegerCircuitSourceRatio
open scoped BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

def synthesizedDirection (J : Matrix ι (Fin (n+1)) ℝ) (p : Fin n → ι) : ι → ℝ :=
  J *ᵥ cofactorDirection J p

theorem covariance_expansion (J : Matrix ι (Fin (n+1)) ℝ) (t : ι → ℝ)
    (hd : (weightedGram J t).det ≠ 0) (a b : ι) :
    (J * (weightedGram J t)⁻¹ * J.transpose) a b =
      ∑ p : Fin n → ι, cofactorWeight J t p *
        synthesizedDirection J p a * synthesizedDirection J p b := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply,
    weightedGram_inverse_expansion J t hd, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ j, ∑ p : Fin n → ι, ∑ i,
        (J a i * (cofactorWeight J t p * cofactorDirection J p i *
          cofactorDirection J p j)) * J b j := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = ∑ p : Fin n → ι, ∑ j, ∑ i,
        (J a i * (cofactorWeight J t p * cofactorDirection J p i *
          cofactorDirection J p j)) * J b j := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [synthesizedDirection, Matrix.mulVec, dotProduct,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

def integerSynthesizedDirection (J : Matrix ι (Fin (n+1)) ℤ)
    (p : Fin n → ι) (a : ι) : ℤ :=
  ∑ j, J a j * ((-1)^(j : ℕ) * (J.submatrix p j.succAbove).det)

theorem integerSynthesizedDirection_cast (J : Matrix ι (Fin (n+1)) ℤ)
    (p : Fin n → ι) (a : ι) :
    (integerSynthesizedDirection J p a : ℝ) =
      synthesizedDirection (J.map (Int.castRingHom ℝ)) p a := by
  simp only [integerSynthesizedDirection, synthesizedDirection, Matrix.mulVec,
    dotProduct, cofactorDirection, Int.cast_sum, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  exact (Int.castRingHom ℝ).map_det (J.submatrix p j.succAbove)

theorem integer_covariance_pairing (J : Matrix ι (Fin (n+1)) ℤ)
    (t : ι → ℝ) (hd : (weightedGram (J.map (Int.castRingHom ℝ)) t).det ≠ 0)
    (x y : ι → ℝ) :
    x ⬝ᵥ ((J.map (Int.castRingHom ℝ) *
        (weightedGram (J.map (Int.castRingHom ℝ)) t)⁻¹ *
        (J.map (Int.castRingHom ℝ)).transpose) *ᵥ y) =
      circuitPairing (integerSynthesizedDirection J)
        (cofactorWeight (J.map (Int.castRingHom ℝ)) t) x y := by
  simp only [dotProduct, Matrix.mulVec, covariance_expansion _ t hd,
    ← integerSynthesizedDirection_cast, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ p : Fin n → ι, ∑ b,
        x a * (cofactorWeight (J.map (Int.castRingHom ℝ)) t p *
          (integerSynthesizedDirection J p a : ℝ) *
          (integerSynthesizedDirection J p b : ℝ) * y b) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ p : Fin n → ι, ∑ a, ∑ b,
        x a * (cofactorWeight (J.map (Int.castRingHom ℝ)) t p *
          (integerSynthesizedDirection J p a : ℝ) *
          (integerSynthesizedDirection J p b : ℝ) * y b) := Finset.sum_comm
    _ = _ := by
      unfold circuitPairing
      simp only [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      ring

theorem integer_covariance_source_ratio (J : Matrix ι (Fin (n+1)) ℤ)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hd : 0 < (weightedGram (J.map (Int.castRingHom ℝ)) t).det)
    (frequency : ι → ℤ) (H : ι → ℝ) (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hc : ∀ p : Fin n → ι, (∑ i, |(integerSynthesizedDirection J p i : ℝ)|) ≤ K)
    (hH : ∀ i, |H i| ≤ B) :
    let R := J.map (Int.castRingHom ℝ) *
      (weightedGram (J.map (Int.castRingHom ℝ)) t)⁻¹ *
      (J.map (Int.castRingHom ℝ)).transpose
    |(fun i => (frequency i : ℝ)) ⬝ᵥ (R *ᵥ H)| ≤
      ((fun i => (frequency i : ℝ)) ⬝ᵥ (R *ᵥ fun i => (frequency i : ℝ))) * K * B := by
  dsimp only
  rw [integer_covariance_pairing J t hd.ne', integer_covariance_pairing J t hd.ne']
  exact circuitPairing_source_ratio _ _
    (fun p => cofactorWeight_nonneg _ t ht hd.le p) frequency H K B hK hB hc hH

def basisCircuitSizeBound (J : Matrix ι (Fin (n+1)) ℤ) : ℝ :=
  ∑ p : Fin n → ι, ∑ i, |(integerSynthesizedDirection J p i : ℝ)|

theorem basisCircuitSizeBound_nonneg (J : Matrix ι (Fin (n+1)) ℤ) :
    0 ≤ basisCircuitSizeBound J := by
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun i _ => abs_nonneg _

theorem integer_covariance_uniform_source_ratio (J : Matrix ι (Fin (n+1)) ℤ)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hd : 0 < (weightedGram (J.map (Int.castRingHom ℝ)) t).det)
    (frequency : ι → ℤ) (H : ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hH : ∀ i, |H i| ≤ B) :
    let R := J.map (Int.castRingHom ℝ) *
      (weightedGram (J.map (Int.castRingHom ℝ)) t)⁻¹ *
      (J.map (Int.castRingHom ℝ)).transpose
    |(fun i => (frequency i : ℝ)) ⬝ᵥ (R *ᵥ H)| ≤
      ((fun i => (frequency i : ℝ)) ⬝ᵥ (R *ᵥ fun i => (frequency i : ℝ))) *
        basisCircuitSizeBound J * B := by
  apply integer_covariance_source_ratio J t ht hd frequency H
    (basisCircuitSizeBound J) B (basisCircuitSizeBound_nonneg J) hB _ hH
  intro p
  unfold basisCircuitSizeBound
  exact Finset.single_le_sum
    (fun q _ => Finset.sum_nonneg fun i _ =>
      abs_nonneg (integerSynthesizedDirection J q i : ℝ)) (Finset.mem_univ p)

end
end RecognitionPhysics.Derivation.Foundation.WilsonWeightedCovarianceExpansion
