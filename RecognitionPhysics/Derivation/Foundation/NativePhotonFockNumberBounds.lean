import RecognitionPhysics.Derivation.Foundation.NativePhotonFockOperators
import RecognitionPhysics.Derivation.Foundation.NativePhotonVacuumBound
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFockNumberBounds

open NativePhotonPhysicalField NativePhotonCreation
open NativePhotonFockOperators NativePhotonVacuumBound
open scoped ENNReal

noncomputable section

theorem createSector_norm_sq_le
    (n : ℕ) (g : Sector 1) (f : Sector n) :
    ‖createSector n g f‖ ^ 2 ≤
      ‖g‖ ^ 2 * (((n : ℝ) + 1) * ‖f‖ ^ 2) := by
  have h : ‖createSector n g f‖ ≤ Real.sqrt ((n : ℝ) + 1) * ‖g‖ * ‖f‖ := by
    simpa only [Nat.cast_add, Nat.cast_one] using createSector_norm_le n g f
  calc
    ‖createSector n g f‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) + 1) * ‖g‖ * ‖f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖g‖ ^ 2 * (((n : ℝ) + 1) * ‖f‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
      ring

theorem annihilateSector_norm_sq_le
    (n : ℕ) (g : Sector 1) (f : Sector (n + 1)) :
    ‖annihilateSector n g f‖ ^ 2 ≤
      ‖g‖ ^ 2 * (((n : ℝ) + 1) * ‖f‖ ^ 2) := by
  have h : ‖annihilateSector n g f‖ ≤ Real.sqrt ((n : ℝ) + 1) * ‖g‖ * ‖f‖ := by
    simpa only [Nat.cast_add, Nat.cast_one] using annihilateSector_norm_le n g f
  calc
    ‖annihilateSector n g f‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) + 1) * ‖g‖ * ‖f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖g‖ ^ 2 * (((n : ℝ) + 1) * ‖f‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
      ring

theorem hasSum_norm_sq (ψ : Carrier) :
    HasSum (fun n => ‖ψ n‖ ^ 2) (‖ψ‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ

theorem hasSum_number_succ (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖ψ (n + 1)‖ ^ 2)
      (numberMoment ψ) := by
  simpa only [Finset.sum_range_one, Nat.cast_zero, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_one] using
      ((hasSum_nat_add_iff' 1).mpr hψ.hasSum)

theorem hasSum_number_add_norm (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * ‖ψ n‖ ^ 2)
      (numberMoment ψ + ‖ψ‖ ^ 2) := by
  simpa only [add_mul, one_mul] using hψ.hasSum.add (hasSum_norm_sq ψ)

theorem summable_creation_sector_norm_sq
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    Summable (fun n => ‖createSector n g (ψ n)‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => createSector_norm_sq_le n g (ψ n))
    ((hasSum_number_add_norm ψ hψ).summable.mul_left (‖g‖ ^ 2))

theorem summable_annihilation_sector_norm_sq
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    Summable (fun n => ‖annihilateSector n g (ψ (n + 1))‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun n => sq_nonneg _)
    (fun n => annihilateSector_norm_sq_le n g (ψ (n + 1)))
    ((hasSum_number_succ ψ hψ).summable.mul_left (‖g‖ ^ 2))

theorem finiteNumber_mem_creation
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    ψ ∈ (creation g).domain := by
  change Memℓp
    (NativePhotonFockShift.raiseFamily (fun n => createSector n g) ψ) 2
  have hs : Summable (fun n =>
      ‖NativePhotonFockShift.raiseFamily (fun m => createSector m g) ψ n‖ ^ 2) := by
    apply (summable_nat_add_iff 1).mp
    exact summable_creation_sector_norm_sq g ψ hψ
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hs

theorem finiteNumber_mem_annihilation
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    ψ ∈ (annihilation g).domain := by
  change Memℓp (fun n => (createSector n g).adjoint (ψ (n + 1))) 2
  apply memℓp_gen
  simpa only [annihilateSector, ENNReal.toReal_ofNat, Real.rpow_two] using
    summable_annihilation_sector_norm_sq g ψ hψ

theorem annihilation_norm_sq_le
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    ‖annihilation g ⟨ψ, finiteNumber_mem_annihilation g ψ hψ⟩‖ ^ 2 ≤
      ‖g‖ ^ 2 * numberMoment ψ := by
  let η : Carrier := annihilation g ⟨ψ, finiteNumber_mem_annihilation g ψ hψ⟩
  change ‖η‖ ^ 2 ≤ ‖g‖ ^ 2 * numberMoment ψ
  apply hasSum_le _ (hasSum_norm_sq η)
    ((hasSum_number_succ ψ hψ).mul_left (‖g‖ ^ 2))
  intro n
  change ‖annihilateSector n g (ψ (n + 1))‖ ^ 2 ≤
    ‖g‖ ^ 2 * (((n : ℝ) + 1) * ‖ψ (n + 1)‖ ^ 2)
  exact annihilateSector_norm_sq_le n g (ψ (n + 1))

theorem creation_norm_sq_le
    (g : Sector 1) (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    ‖creation g ⟨ψ, finiteNumber_mem_creation g ψ hψ⟩‖ ^ 2 ≤
      ‖g‖ ^ 2 * (numberMoment ψ + ‖ψ‖ ^ 2) := by
  let η : Carrier := creation g ⟨ψ, finiteNumber_mem_creation g ψ hψ⟩
  have hzero : η 0 = 0 := rfl
  have hs : HasSum (fun n => ‖η (n + 1)‖ ^ 2) (‖η‖ ^ 2) := by
    simpa only [Finset.sum_range_one, hzero, norm_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero] using
      ((hasSum_nat_add_iff' 1).mpr (hasSum_norm_sq η))
  change ‖η‖ ^ 2 ≤ ‖g‖ ^ 2 * (numberMoment ψ + ‖ψ‖ ^ 2)
  apply hasSum_le _ hs
    ((hasSum_number_add_norm ψ hψ).mul_left (‖g‖ ^ 2))
  intro n
  change ‖createSector n g (ψ n)‖ ^ 2 ≤
    ‖g‖ ^ 2 * (((n : ℝ) + 1) * ‖ψ n‖ ^ 2)
  exact createSector_norm_sq_le n g (ψ n)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFockNumberBounds
