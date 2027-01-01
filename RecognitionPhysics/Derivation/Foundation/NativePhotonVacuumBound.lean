import RecognitionPhysics.Derivation.Foundation.NativePhotonNumberOperator
import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonVacuumBound

open NativePhotonPhysicalField NativePhotonNumberOperator NativePhotonPhysicalVacuum
open scoped ENNReal

noncomputable section

def vacuumPart (ψ : Carrier) : Carrier := lp.single 2 0 (ψ 0)

theorem norm_sub_vacuumPart_sq (ψ : Carrier) :
    ‖ψ - vacuumPart ψ‖ ^ 2 = ‖ψ‖ ^ 2 - ‖ψ 0‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Finset.sum_singleton, vacuumPart]
    using lp.norm_compl_sum_single (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ {0}

theorem number_inner_coordinate (ψ : numberOperator.domain) (n : ℕ) :
    (inner ℂ ((ψ : Carrier) n) (numberOperator ψ n)).re =
      (n : ℝ) * ‖(ψ : Carrier) n‖ ^ 2 := by
  rw [numberOperator_apply, inner_smul_right]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  rfl

theorem norm_sub_vacuumPart_sq_le_number (ψ : numberOperator.domain) :
    ‖(ψ : Carrier) - vacuumPart ψ‖ ^ 2 ≤
      (inner ℂ (ψ : Carrier) (numberOperator ψ)).re := by
  have hs : HasSum
      (fun n => (inner ℂ ((ψ : Carrier) n) (numberOperator ψ n)).re)
      (inner ℂ (ψ : Carrier) (numberOperator ψ)).re :=
    RCLike.hasSum_re ℂ (lp.hasSum_inner (𝕜 := ℂ) (ψ : Carrier) (numberOperator ψ))
  have hn : HasSum (fun n => ‖((ψ : Carrier) - vacuumPart ψ) n‖ ^ 2)
      (‖(ψ : Carrier) - vacuumPart ψ‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        ((ψ : Carrier) - vacuumPart ψ)
  apply hasSum_le _ hn hs
  intro n
  rw [number_inner_coordinate]
  cases n with
  | zero =>
      simp only [vacuumPart, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self,
        sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), Nat.cast_zero, zero_mul, le_refl]
  | succ n =>
      simp only [lp.coeFn_sub, Pi.sub_apply]
      rw [show vacuumPart (ψ : Carrier) (n + 1) = 0 from
        lp.single_apply_ne 2 0 ((ψ : Carrier) 0) (Nat.succ_ne_zero n)]
      simp only [sub_zero, Nat.cast_add, Nat.cast_one]
      nlinarith [sq_nonneg ‖(ψ : Carrier) (n + 1)‖, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem zeroSector_norm_sq_ge (ψ : numberOperator.domain) :
    ‖(ψ : Carrier)‖ ^ 2 - (inner ℂ (ψ : Carrier) (numberOperator ψ)).re ≤
      ‖(ψ : Carrier) 0‖ ^ 2 := by
  have h := norm_sub_vacuumPart_sq_le_number ψ
  rw [norm_sub_vacuumPart_sq] at h
  linarith

theorem vacuum_inner_norm (ψ : Carrier) :
    ‖inner ℂ vacuum ψ‖ = ‖ψ 0‖ := by
  obtain ⟨c, hc⟩ := zeroSector_eq_smul (ψ 0)
  rw [vacuum, lp.inner_single_left, hc, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) vacuumSector_norm, mul_one,
    norm_smul, vacuumSector_norm, mul_one]

theorem vacuum_overlap_sq_ge (ψ : numberOperator.domain) :
    ‖(ψ : Carrier)‖ ^ 2 - (inner ℂ (ψ : Carrier) (numberOperator ψ)).re ≤
      ‖inner ℂ vacuum (ψ : Carrier)‖ ^ 2 := by
  rw [vacuum_inner_norm]
  exact zeroSector_norm_sq_ge ψ

def HasFiniteNumber (ψ : Carrier) : Prop :=
  Summable (fun n : ℕ => (n : ℝ) * ‖ψ n‖ ^ 2)

def numberMoment (ψ : Carrier) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * ‖ψ n‖ ^ 2

theorem numberMoment_nonneg (ψ : Carrier) : 0 ≤ numberMoment ψ :=
  tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

theorem numberOperator_hasFiniteNumber (ψ : numberOperator.domain) :
    HasFiniteNumber (ψ : Carrier) := by
  have hs : HasSum
      (fun n => (inner ℂ ((ψ : Carrier) n) (numberOperator ψ n)).re)
      (inner ℂ (ψ : Carrier) (numberOperator ψ)).re :=
    RCLike.hasSum_re ℂ (lp.hasSum_inner (𝕜 := ℂ) (ψ : Carrier) (numberOperator ψ))
  simpa only [HasFiniteNumber, number_inner_coordinate] using hs.summable

theorem numberMoment_eq_inner (ψ : numberOperator.domain) :
    numberMoment (ψ : Carrier) = (inner ℂ (ψ : Carrier) (numberOperator ψ)).re := by
  rw [lp.inner_eq_tsum, Complex.re_tsum
    (lp.summable_inner (𝕜 := ℂ) (ψ : Carrier) (numberOperator ψ))]
  exact tsum_congr fun n => (number_inner_coordinate ψ n).symm

theorem norm_sub_vacuumPart_sq_le_numberMoment (ψ : Carrier)
    (hψ : HasFiniteNumber ψ) : ‖ψ - vacuumPart ψ‖ ^ 2 ≤ numberMoment ψ := by
  have hn : HasSum (fun n => ‖(ψ - vacuumPart ψ) n‖ ^ 2)
      (‖ψ - vacuumPart ψ‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (ψ - vacuumPart ψ)
  apply hasSum_le _ hn hψ.hasSum
  intro n
  cases n with
  | zero =>
      simp only [vacuumPart, lp.coeFn_sub, Pi.sub_apply, lp.single_apply_self,
        sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), Nat.cast_zero, zero_mul, le_refl]
  | succ n =>
      simp only [lp.coeFn_sub, Pi.sub_apply]
      rw [show vacuumPart ψ (n + 1) = 0 from
        lp.single_apply_ne 2 0 (ψ 0) (Nat.succ_ne_zero n)]
      simp only [sub_zero, Nat.cast_add, Nat.cast_one]
      nlinarith [sq_nonneg ‖ψ (n + 1)‖, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem vacuum_overlap_sq_ge_numberMoment (ψ : Carrier) (hψ : HasFiniteNumber ψ) :
    ‖ψ‖ ^ 2 - numberMoment ψ ≤ ‖inner ℂ vacuum ψ‖ ^ 2 := by
  have h := norm_sub_vacuumPart_sq_le_numberMoment ψ hψ
  rw [norm_sub_vacuumPart_sq] at h
  rw [vacuum_inner_norm]
  linarith

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonVacuumBound
