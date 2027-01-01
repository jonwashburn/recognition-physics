import RecognitionPhysics.Derivation.Foundation.NativePhotonHeatTransfer
import RecognitionPhysics.Derivation.Foundation.NativePhotonPhysicalVacuum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonColoredResolvent

open NativePhotonPhysicalField
noncomputable section

set_option synthInstance.maxHeartbeats 50000
set_option maxHeartbeats 2000000

local instance (n : ℕ) : NormedSpace ℂ (Sector n) :=
  (physicalSubmodule n).normedSpace
local instance : NormedSpace ℂ Carrier := inferInstance
local instance : Nontrivial Carrier := by
  refine ⟨⟨NativePhotonPhysicalVacuum.vacuum, 0, ?_⟩⟩
  intro h
  have hn := NativePhotonPhysicalVacuum.vacuum_norm
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

abbrev Operator := Carrier →L[ℂ] Carrier

def scaled (a lam : ℝ) (T : Operator) : Operator := ((a / lam : ℝ) : ℂ) • T

theorem scaled_norm_le {a lam : ℝ} (ha : 0 ≤ a) (hg : a < lam)
    (T : Operator) (hT : ‖T‖ ≤ 1) : ‖scaled a lam T‖ ≤ a / lam := by
  have hl : 0 < lam := lt_of_le_of_lt ha hg
  rw [scaled, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg ha hl.le)]
  exact (mul_le_mul_of_nonneg_left hT (div_nonneg ha hl.le)).trans_eq (mul_one _)

theorem scaled_norm_lt {a lam : ℝ} (ha : 0 ≤ a) (hg : a < lam)
    (T : Operator) (hT : ‖T‖ ≤ 1) : ‖scaled a lam T‖ < 1 :=
  (scaled_norm_le ha hg T hT).trans_lt ((div_lt_one (lt_of_le_of_lt ha hg)).mpr hg)

def resolvent (a lam : ℝ) (T : Operator) : Operator :=
  ((lam⁻¹ : ℝ) : ℂ) • ∑' n : ℕ, (scaled a lam T) ^ n

theorem factor {a lam : ℝ} (hl : lam ≠ 0) (T : Operator) :
    (lam : ℂ) • (1 : Operator) - (a : ℂ) • T =
      (lam : ℂ) • (1 - scaled a lam T) := by
  rw [smul_sub, scaled, smul_smul]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp

theorem left_inverse {a lam : ℝ} (ha : 0 ≤ a) (hg : a < lam)
    (T : Operator) (hT : ‖T‖ ≤ 1) :
    ((lam : ℂ) • (1 : Operator) - (a : ℂ) • T) * resolvent a lam T = 1 := by
  have hl : lam ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hg)
  rw [factor hl T, resolvent, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hl, Complex.ofReal_one,
    one_smul]
  exact mul_neg_geom_series _ (scaled_norm_lt ha hg T hT)

theorem right_inverse {a lam : ℝ} (ha : 0 ≤ a) (hg : a < lam)
    (T : Operator) (hT : ‖T‖ ≤ 1) :
    resolvent a lam T * ((lam : ℂ) • (1 : Operator) - (a : ℂ) • T) = 1 := by
  have hl : lam ≠ 0 := ne_of_gt (lt_of_le_of_lt ha hg)
  rw [factor hl T, resolvent, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hl, Complex.ofReal_one,
    one_smul]
  exact geom_series_mul_neg _ (scaled_norm_lt ha hg T hT)

theorem series_norm_le {a lam : ℝ} (ha : 0 ≤ a) (hg : a < lam)
    (T : Operator) (hT : ‖T‖ ≤ 1) :
    ‖∑' n : ℕ, (scaled a lam T) ^ n‖ ≤ (1 - a / lam)⁻¹ := by
  have hl : 0 < lam := lt_of_le_of_lt ha hg
  have hb : |a / lam| < 1 := by
    rw [abs_of_nonneg (div_nonneg ha hl.le)]
    exact (div_lt_one hl).mpr hg
  have hs := summable_norm_geometric_of_norm_lt_one (scaled_norm_lt ha hg T hT)
  calc
    _ ≤ ∑' n : ℕ, ‖(scaled a lam T) ^ n‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' n : ℕ, (a / lam) ^ n := Summable.tsum_le_tsum
      (fun n => (norm_pow_le _ n).trans (pow_le_pow_left₀ (norm_nonneg _)
        (scaled_norm_le ha hg T hT) n)) hs (summable_geometric_of_abs_lt_one hb)
    _ = _ := tsum_geometric_of_abs_lt_one hb

theorem resolvent_norm_le {a lam : ℝ} (ha : 0 ≤ a) (hg : a < lam)
    (T : Operator) (hT : ‖T‖ ≤ 1) : ‖resolvent a lam T‖ ≤ (lam - a)⁻¹ := by
  have hl : 0 < lam := lt_of_le_of_lt ha hg
  rw [resolvent, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hl)]
  calc
    _ ≤ lam⁻¹ * (1 - a / lam)⁻¹ :=
      mul_le_mul_of_nonneg_left (series_norm_le ha hg T hT) (inv_pos.mpr hl).le
    _ = (lam - a)⁻¹ := by field_simp

def colored {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t) (a : ℝ) : Operator :=
  (a : ℂ) • NativePhotonHeatTransfer.transfer hCE ht

def fieldResolvent {CE t : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t)
    (a lam : ℝ) : Operator := resolvent a lam (NativePhotonHeatTransfer.transfer hCE ht)

theorem field_left_inverse {CE t a lam : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hg : a < lam) :
    ((lam : ℂ) • (1 : Operator) - colored hCE ht a) *
      fieldResolvent hCE ht a lam = 1 :=
  left_inverse ha hg _ (NativePhotonHeatTransfer.transfer_norm_le hCE ht)

theorem field_right_inverse {CE t a lam : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hg : a < lam) :
    fieldResolvent hCE ht a lam *
      ((lam : ℂ) • (1 : Operator) - colored hCE ht a) = 1 :=
  right_inverse ha hg _ (NativePhotonHeatTransfer.transfer_norm_le hCE ht)

theorem field_norm_le {CE t a lam : ℝ} (hCE : 0 ≤ CE) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hg : a < lam) :
    ‖fieldResolvent hCE ht a lam‖ ≤ (lam - a)⁻¹ :=
  resolvent_norm_le ha hg _ (NativePhotonHeatTransfer.transfer_norm_le hCE ht)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonColoredResolvent
