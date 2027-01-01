import RecognitionPhysics.Derivation.Foundation.NativePhotonFieldCommutator

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonNumberFieldDomain

open NativePhotonPhysicalField NativePhotonNumberOperator NativePhotonVacuumBound
open NativePhotonCreation NativePhotonFockOperators NativePhotonFockNumberBounds
open NativePhotonAnnihilationEnergy NativePhotonFockEnergyBounds
open scoped ENNReal InnerProductSpace

noncomputable section
set_option maxHeartbeats 500000

theorem finiteNumber_hasFiniteEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : Carrier) (hψ : HasFiniteNumber ψ) : HasFiniteEnergy hCE ψ := by
  apply Summable.of_nonneg_of_le (fun n => energy_nonneg hCE n (ψ n))
    (fun n => ?_) (hψ.mul_left (NativePhotonDispersion.band CE))
  calc
    (inner ℂ (ψ n) (energy hCE n (ψ n))).re ≤
        ‖ψ n‖ * ‖energy hCE n (ψ n)‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖ψ n‖ * ((n : ℝ) * NativePhotonDispersion.band CE * ‖ψ n‖) :=
      mul_le_mul_of_nonneg_left (energy_norm_le hCE n (ψ n)) (norm_nonneg _)
    _ = NativePhotonDispersion.band CE * ((n : ℝ) * ‖ψ n‖ ^ 2) := by ring

theorem finiteNumber_add (ψ η : Carrier)
    (hψ : HasFiniteNumber ψ) (hη : HasFiniteNumber η) : HasFiniteNumber (ψ + η) := by
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
    (fun n => ?_) ((hψ.add hη).mul_left 2)
  simp only [lp.coeFn_add, Pi.add_apply]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hb : ‖ψ n + η n‖ ^ 2 ≤ 2 * (‖ψ n‖ ^ 2 + ‖η n‖ ^ 2) := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (ψ n) (η n)) 2
    nlinarith [sq_nonneg (‖ψ n‖ - ‖η n‖)]
  nlinarith [mul_le_mul_of_nonneg_left hb hn]

theorem numberDomain_summable_sq (ψ : Carrier) (hψ : ψ ∈ numberOperator.domain) :
    Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2) := by
  have hnum : Memℓp (fun n => numberSector n (ψ n)) 2 := hψ
  have hs := hnum.summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, numberSector_norm, mul_pow] using hs

theorem numberDomain_summable_shift_sq (ψ : Carrier) (hψ : ψ ∈ numberOperator.domain) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2) := by
  have hs := ((numberDomain_summable_sq ψ hψ).add
    ((numberOperator_hasFiniteNumber ⟨ψ, hψ⟩).mul_left 2)).add
      (hasSum_norm_sq ψ).summable
  convert hs using 1
  ext n
  ring

theorem creation_finiteNumber_of_numberDomain (g : Sector 1)
    (ψ : Carrier) (hψ : ψ ∈ numberOperator.domain) :
    HasFiniteNumber (creation g ⟨ψ,
      finiteNumber_mem_creation g ψ (numberOperator_hasFiniteNumber ⟨ψ, hψ⟩)⟩) := by
  change Summable (fun n : ℕ => (n : ℝ) * ‖creation g
    ⟨ψ, finiteNumber_mem_creation g ψ (numberOperator_hasFiniteNumber ⟨ψ, hψ⟩)⟩ n‖ ^ 2)
  apply (summable_nat_add_iff 1).mp
  change Summable (fun n => ((n + 1 : ℕ) : ℝ) * ‖createSector n g (ψ n)‖ ^ 2)
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((numberDomain_summable_shift_sq ψ hψ).mul_left (‖g‖ ^ 2))
  simp only [Nat.cast_add, Nat.cast_one]
  calc
    ((n : ℝ) + 1) * ‖createSector n g (ψ n)‖ ^ 2 ≤
        ((n : ℝ) + 1) * (‖g‖ ^ 2 * (((n : ℝ) + 1) * ‖ψ n‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (createSector_norm_sq_le n g (ψ n)) (by positivity)
    _ = ‖g‖ ^ 2 * (((n : ℝ) + 1) ^ 2 * ‖ψ n‖ ^ 2) := by ring

theorem annihilation_finiteNumber_of_numberDomain (g : Sector 1)
    (ψ : Carrier) (hψ : ψ ∈ numberOperator.domain) :
    HasFiniteNumber (annihilation g ⟨ψ,
      finiteNumber_mem_annihilation g ψ (numberOperator_hasFiniteNumber ⟨ψ, hψ⟩)⟩) := by
  change Summable (fun n : ℕ => (n : ℝ) * ‖annihilateSector n g (ψ (n + 1))‖ ^ 2)
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ‖ψ (n + 1)‖ ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (numberDomain_summable_sq ψ hψ)
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (hs.mul_left (‖g‖ ^ 2))
  calc
    (n : ℝ) * ‖annihilateSector n g (ψ (n + 1))‖ ^ 2 ≤
        (n : ℝ) * (‖g‖ ^ 2 * (((n : ℝ) + 1) * ‖ψ (n + 1)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (annihilateSector_norm_sq_le n g (ψ (n + 1)))
        (Nat.cast_nonneg n)
    _ ≤ ((n : ℝ) + 1) * (‖g‖ ^ 2 * (((n : ℝ) + 1) * ‖ψ (n + 1)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ‖g‖ ^ 2 * (((n : ℝ) + 1) ^ 2 * ‖ψ (n + 1)‖ ^ 2) := by ring

theorem sourceFieldValue_finiteNumber_of_numberDomain {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : ψ ∈ numberOperator.domain)
    (he : HasFiniteEnergy hCE ψ) :
    HasFiniteNumber (sourceFieldValue hCE z ψ he) := by
  unfold sourceFieldValue
  exact finiteNumber_add _ _
    (creation_finiteNumber_of_numberDomain (energy hCE 1 z) ψ hψ)
    (annihilation_finiteNumber_of_numberDomain (energy hCE 1 z) ψ hψ)

theorem sourceFieldValue_finiteEnergy_of_numberDomain {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : Carrier) (hψ : ψ ∈ numberOperator.domain)
    (he : HasFiniteEnergy hCE ψ) :
    HasFiniteEnergy hCE (sourceFieldValue hCE z ψ he) :=
  finiteNumber_hasFiniteEnergy hCE _
    (sourceFieldValue_finiteNumber_of_numberDomain hCE z ψ hψ he)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonNumberFieldDomain
