import RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionEnergy
import RecognitionPhysics.Derivation.Foundation.NativePhotonInsertionCosets
import RecognitionPhysics.Derivation.Foundation.NativePhotonOrthogonalSymmetrization

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonCreationEnergy

open MeasureTheory
open NativePhotonDispersion NativePhotonMomentumMeasure NativePhotonFreeField
open NativePhotonBosonicSector NativePhotonSymmetrization
open NativePhotonOrthogonalSymmetrization NativePhotonTensorInsertion
open NativePhotonCreation NativePhotonCoordinateEnergy
open NativePhotonWeightedInsertion NativePhotonInsertionCosets NativePhotonInsertionEnergy
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

theorem commuting_selfAdjoint_row_norm_sq_le
    {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : ι → E →L[ℂ] E) (hS : ∀ i, IsSelfAdjoint (S i))
    (hcomm : ∀ i j x, S i (S j x) = S j (S i x)) (v : ι → E) :
    ‖∑ i, S i (v i)‖ ^ 2 ≤ ∑ i, ∑ j, ‖S j (v i)‖ ^ 2 := by
  classical
  have hcross (i j : ι) : inner ℂ (S i (v i)) (S j (v j)) =
      inner ℂ (S j (v i)) (S i (v j)) := by
    have hi := (hS i).isSymmetric (v i) (S j (v j))
    have hj := (hS j).isSymmetric (v i) (S i (v j))
    change inner ℂ (S i (v i)) (S j (v j)) =
      inner ℂ (v i) (S i (S j (v j))) at hi
    change inner ℂ (S j (v i)) (S i (v j)) =
      inner ℂ (v i) (S j (S i (v j))) at hj
    rw [hi, hcomm i j (v j)]
    exact hj.symm
  have hpair (i j : ι) : (inner ℂ (S i (v i)) (S j (v j))).re ≤
      (‖S j (v i)‖ ^ 2 + ‖S i (v j)‖ ^ 2) / 2 := by
    rw [hcross]
    have hcs := re_inner_le_norm (𝕜 := ℂ) (S j (v i)) (S i (v j))
    change (inner ℂ (S j (v i)) (S i (v j))).re ≤
      ‖S j (v i)‖ * ‖S i (v j)‖ at hcs
    nlinarith [sq_nonneg (‖S j (v i)‖ - ‖S i (v j)‖)]
  have hswap : (∑ i, ∑ j, ‖S i (v j)‖ ^ 2) = ∑ i, ∑ j, ‖S j (v i)‖ ^ 2 :=
    Finset.sum_comm
  calc
    ‖∑ i, S i (v i)‖ ^ 2 =
        ∑ i, ∑ j, (inner ℂ (S i (v i)) (S j (v j))).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
      simp only [sum_inner, inner_sum, RCLike.re_eq_complex_re, Complex.re_sum]
      exact Finset.sum_comm
    _ ≤ ∑ i, ∑ j, (‖S j (v i)‖ ^ 2 + ‖S i (v j)‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hpair i j
    _ = ∑ i, ∑ j, ‖S j (v i)‖ ^ 2 := by
      simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hswap]
      ring

theorem sqrtCoordinateEnergy_commute {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (i j : Fin n) (f : RawSector n) :
    sqrtCoordinateEnergy hCE n i (sqrtCoordinateEnergy hCE n j f) =
      sqrtCoordinateEnergy hCE n j (sqrtCoordinateEnergy hCE n i f) := by
  apply Lp.ext
  filter_upwards [sqrtCoordinateEnergy_ae hCE n i (sqrtCoordinateEnergy hCE n j f),
    sqrtCoordinateEnergy_ae hCE n j f,
    sqrtCoordinateEnergy_ae hCE n j (sqrtCoordinateEnergy hCE n i f),
    sqrtCoordinateEnergy_ae hCE n i f] with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, smul_smul, smul_smul, mul_comm]

theorem permutation_energy_expectation {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (σ : Equiv.Perm (Fin n)) (f : RawSector n) :
    (inner ℂ (permutation n σ f) (sectorOperator hCE n (permutation n σ f))).re =
      (inner ℂ f (sectorOperator hCE n f)).re := by
  rw [← permutation_sectorOperator hCE n σ f]
  have hi := (permutationIsometry n σ).inner_map_map f (sectorOperator hCE n f)
  change inner ℂ (permutation n σ f) (permutation n σ (sectorOperator hCE n f)) =
    inner ℂ f (sectorOperator hCE n f) at hi
  exact congrArg Complex.re hi

theorem weighted_swap_sum_norm_sq_le {CE : ℝ} (hCE : 0 ≤ CE)
    (n : ℕ) (x : RawSector (n + 1)) :
    ‖∑ j : Fin (n + 1), sqrtCoordinateEnergy hCE (n + 1) j
        (permutation (n + 1) (Equiv.swap 0 j) x)‖ ^ 2 ≤
      (n + 1 : ℝ) * (inner ℂ x (sectorOperator hCE (n + 1) x)).re := by
  classical
  calc
    ‖∑ j : Fin (n + 1), sqrtCoordinateEnergy hCE (n + 1) j
        (permutation (n + 1) (Equiv.swap 0 j) x)‖ ^ 2 ≤
        ∑ j : Fin (n + 1), ∑ i : Fin (n + 1),
          ‖sqrtCoordinateEnergy hCE (n + 1) i
            (permutation (n + 1) (Equiv.swap 0 j) x)‖ ^ 2 := by
      exact commuting_selfAdjoint_row_norm_sq_le
        (fun j => sqrtCoordinateEnergy hCE (n + 1) j)
        (fun j => sqrtCoordinateEnergy_isSelfAdjoint hCE (n + 1) j)
        (fun i j f => sqrtCoordinateEnergy_commute hCE (n + 1) i j f)
        (fun j => permutation (n + 1) (Equiv.swap 0 j) x)
    _ = ∑ j : Fin (n + 1),
        (inner ℂ (permutation (n + 1) (Equiv.swap 0 j) x)
          (sectorOperator hCE (n + 1) (permutation (n + 1) (Equiv.swap 0 j) x))).re := by
      apply Finset.sum_congr rfl
      intro j _
      exact sum_sqrtCoordinateEnergy_norm_sq hCE (n + 1) _
    _ = ∑ _j : Fin (n + 1), (inner ℂ x (sectorOperator hCE (n + 1) x)).re := by
      apply Finset.sum_congr rfl
      intro j _
      exact permutation_energy_expectation hCE (n + 1) (Equiv.swap 0 j) x
    _ = (n + 1 : ℝ) * (inner ℂ x (sectorOperator hCE (n + 1) x)).re := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem createSector_sqrt_coe {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : NativePhotonPhysicalField.Sector 1) (f : NativePhotonPhysicalField.Sector n) :
    (createSector n (sqrtOnePhoton hCE g) f : RawSector (n + 1)) =
      ((Real.sqrt (n + 1) / (n + 1) : ℝ) : ℂ) •
        ∑ j : Fin (n + 1), sqrtCoordinateEnergy hCE (n + 1) j
          (permutation (n + 1) (Equiv.swap 0 j) (insert n g f)) := by
  classical
  have hscalar : (Real.sqrt (n + 1) : ℂ) * (n + 1 : ℂ)⁻¹ =
      ((Real.sqrt (n + 1) / (n + 1) : ℝ) : ℂ) := by
    simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  change (Real.sqrt (n + 1) : ℂ) •
    symmetrizer (n + 1) (insert n (sqrtOnePhoton hCE g) f) = _
  rw [symmetrizer_insert_eq_swap_average n (sqrtOnePhoton hCE g) f f.property.1,
    smul_smul, hscalar]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [insert_sqrtOnePhoton, permutation_sqrtCoordinateEnergy, Equiv.swap_apply_left]

theorem createSector_sqrt_norm_sq_le_insert_energy {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : NativePhotonPhysicalField.Sector 1) (f : NativePhotonPhysicalField.Sector n) :
    ‖createSector n (sqrtOnePhoton hCE g) f‖ ^ 2 ≤
      (inner ℂ (insert n g f) (sectorOperator hCE (n + 1) (insert n g f))).re := by
  classical
  let x : RawSector (n + 1) := insert n g f
  let Y : RawSector (n + 1) := ∑ j : Fin (n + 1),
    sqrtCoordinateEnergy hCE (n + 1) j (permutation (n + 1) (Equiv.swap 0 j) x)
  let E : ℝ := (inner ℂ x (sectorOperator hCE (n + 1) x)).re
  have hm : 0 < (n + 1 : ℝ) := by positivity
  have hc : 0 ≤ Real.sqrt (n + 1) / (n + 1) := by positivity
  have hb : ‖Y‖ ^ 2 ≤ (n + 1 : ℝ) * E := weighted_swap_sum_norm_sq_le hCE n x
  have heq : (createSector n (sqrtOnePhoton hCE g) f : RawSector (n + 1)) =
      ((Real.sqrt (n + 1) / (n + 1) : ℝ) : ℂ) • Y := createSector_sqrt_coe hCE n g f
  change ‖(createSector n (sqrtOnePhoton hCE g) f : RawSector (n + 1))‖ ^ 2 ≤ E
  calc
    ‖(createSector n (sqrtOnePhoton hCE g) f : RawSector (n + 1))‖ ^ 2 =
        (Real.sqrt (n + 1) / (n + 1)) ^ 2 * ‖Y‖ ^ 2 := by
      rw [heq, norm_smul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hc]
    _ = ‖Y‖ ^ 2 / (n + 1) := by
      rw [div_pow, Real.sq_sqrt hm.le]
      field_simp [ne_of_gt hm] <;> ring
    _ ≤ ((n + 1 : ℝ) * E) / (n + 1) := div_le_div_of_nonneg_right hb hm.le
    _ = E := by field_simp [ne_of_gt hm]

theorem createSector_sqrt_norm_sq_le {CE : ℝ} (hCE : 0 ≤ CE) (n : ℕ)
    (g : NativePhotonPhysicalField.Sector 1) (f : NativePhotonPhysicalField.Sector n) :
    ‖createSector n (sqrtOnePhoton hCE g) f‖ ^ 2 ≤
      ‖sqrtOnePhoton hCE g‖ ^ 2 * ‖f‖ ^ 2 +
        ‖g‖ ^ 2 * (inner ℂ f (NativePhotonPhysicalField.energy hCE n f)).re := by
  rw [← physical_insert_energy]
  exact createSector_sqrt_norm_sq_le_insert_energy hCE n g f

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonCreationEnergy
