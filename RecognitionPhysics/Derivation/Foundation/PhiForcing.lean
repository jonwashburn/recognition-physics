import Mathlib
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Foundation.LawOfExistence
import RecognitionPhysics.Derivation.Foundation.DiscretenessForcing
import RecognitionPhysics.Derivation.Foundation.LedgerForcing
import RecognitionPhysics.Derivation.Foundation.PhiForcingDerived

/-!
# A positive scale subject to a recurrence

The positive solution of the golden equation is unique. The definition
of self-similarity used here includes the algebraic constraint. For its
connection to additive level closure, see PhiForcingDerived.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PhiForcing

open Real

noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_equation : φ^2 = φ + 1 := by
  simp only [φ, sq]
  have h5 : (0 : ℝ) ≤ 5 := by norm_num
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt h5
  field_simp
  nlinarith [Real.sq_sqrt h5, sq_nonneg (Real.sqrt 5)]

theorem phi_pos : 0 < φ := by
  simp only [φ]
  have h5 : Real.sqrt 5 > 2 := by
    have h4 : (4 : ℝ) < 5 := by norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc Real.sqrt 5 > Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) h4
      _ = 2 := hsqrt4
  linarith

theorem phi_gt_one : φ > 1 := by
  simp only [φ]
  have h5 : Real.sqrt 5 > 2 := by
    have h4 : (4 : ℝ) < 5 := by norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc Real.sqrt 5 > Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) h4
      _ = 2 := hsqrt4
  linarith

theorem phi_lt_two : φ < 2 := by
  simp only [φ]
  have h5 : Real.sqrt 5 < 3 := by
    have h9 : (5 : ℝ) < 9 := by norm_num
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num : (3 : ℝ) ≥ 0)]
    calc Real.sqrt 5 < Real.sqrt 9 := Real.sqrt_lt_sqrt (by norm_num) h9
      _ = 3 := hsqrt9
  linarith

theorem phi_gt_onePointSixOneEight : φ > (1.618 : ℝ) := by
  simp only [φ]
  have h5 : Real.sqrt 5 > (2.236 : ℝ) := by
    have h : (2.236 : ℝ)^2 < 5 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.236)]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  linarith

theorem phi_lt_onePointSixOneNine : φ < (1.619 : ℝ) := by
  simp only [φ]
  have h5 : Real.sqrt 5 < (2.238 : ℝ) := by
    have h : (5 : ℝ) < (2.238 : ℝ)^2 := by norm_num
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.238)]
    exact Real.sqrt_lt_sqrt (by norm_num) h
  linarith

theorem phi_lt_onePointEight : φ < (1.8 : ℝ) :=
  lt_trans phi_lt_onePointSixOneNine (by norm_num)

theorem phi_gt_onePointSix : φ > (1.6 : ℝ) :=
  lt_trans (by norm_num) phi_gt_onePointSixOneEight

theorem phi_inv : φ⁻¹ = φ - 1 := by
  have hphi_ne : φ ≠ 0 := phi_pos.ne'
  have h := phi_equation

  have h1 : φ^2 / φ = (φ + 1) / φ := by rw [h]
  have h2 : φ = 1 + φ⁻¹ := by
    field_simp at h1
    field_simp
    nlinarith [phi_pos]
  linarith

theorem J_phi : LawOfExistence.J φ = φ - 3/2 := by
  simp only [LawOfExistence.J]
  rw [phi_inv]
  ring

structure SelfSimilar where

  ratio : ℝ
  ratio_pos : 0 < ratio
  ratio_ne_one : ratio ≠ 1

  scale_invariant :
    ∃ S : PhiForcingDerived.GeometricScaleSequence,
      S.ratio = ratio ∧ S.isClosed

def satisfies_golden_constraint (r : ℝ) : Prop := r^2 = r + 1

theorem self_similar_forces_golden_constraint (S : SelfSimilar) :
    satisfies_golden_constraint S.ratio := by
  rcases S.scale_invariant with ⟨G, hratio, hclosed⟩
  unfold satisfies_golden_constraint
  rw [← hratio]
  exact PhiForcingDerived.closure_forces_golden_equation G hclosed

theorem phi_satisfies : satisfies_golden_constraint φ := phi_equation

theorem golden_constraint_unique {r : ℝ} (hr_pos : 0 < r) (hr_eq : satisfies_golden_constraint r) :
    r = φ := by

  simp only [satisfies_golden_constraint] at hr_eq
  have h : r^2 - r - 1 = 0 := by linarith

  have h5 : Real.sqrt 5 > 2 := by
    have h4 : (4 : ℝ) < 5 := by norm_num
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    calc Real.sqrt 5 > Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) h4
      _ = 2 := hsqrt4

  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)

  have hphi_satisfies : φ^2 = φ + 1 := phi_equation

  nlinarith [sq_nonneg (r - φ), sq_nonneg (r + φ - 1), phi_pos, hsq5]

theorem phi_unique_self_similar {r : ℝ} (hr_pos : 0 < r) (hr_eq : satisfies_golden_constraint r) :
    r = φ :=
  golden_constraint_unique hr_pos hr_eq

structure DiscreteLedger where

  ledger : LedgerForcing.EventLedger

  discrete_space : DiscretenessForcing.DiscreteConfigSpace

def is_self_similar (_L : DiscreteLedger) (r : ℝ) : Prop :=
  ∃ S : SelfSimilar, S.ratio = r

theorem phi_forced (L : DiscreteLedger) (r : ℝ) (hr : is_self_similar L r) : r = φ := by
  rcases hr with ⟨S, rfl⟩
  exact golden_constraint_unique S.ratio_pos (self_similar_forces_golden_constraint S)

noncomputable def J_bit : ℝ := Real.log φ

theorem J_bit_pos : 0 < J_bit := Real.log_pos phi_gt_one

noncomputable def E_coh : ℝ := φ^(-5 : ℤ)

theorem E_coh_pos : 0 < E_coh := by
  simp only [E_coh]
  exact zpow_pos phi_pos (-5)

theorem phi_forcing_principle :
    (φ^2 = φ + 1) ∧
    (∀ r : ℝ, r > 0 → r^2 = r + 1 → r = φ) ∧
    (0 < J_bit) ∧
    (0 < E_coh)
  := ⟨phi_equation,
      fun _ hr heq => golden_constraint_unique hr heq,
      J_bit_pos, E_coh_pos⟩

end PhiForcing
end Foundation
end RecognitionPhysics.Derivation
