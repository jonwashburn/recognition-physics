import RecognitionPhysics.Derivation.Constants.AlphaGenesis.AlphaFiniteBalanceBridgeProbe
import RecognitionPhysics.Derivation.Constants.LoopRateCalibration

/-!
# What must the neighbors contribute to an exit rate?

Here the weights of the central site and one neighbor have ratio φ.
The transition to that neighbor is a sixth of the total exit rate.
A unit edge then fixes the sum of all further contributions at the neighbor,
in units of the central balancing factor.
-/

namespace RecognitionPhysics.Derivation.Constants.ExitBalance
noncomputable section

open AlphaGenesis.FiniteBalanceKernel AlphaGenesis.AlphaFiniteBalanceBridgeProbe
open AlphaGenesis.AlphaCorrectionCorrespondenceProbe

variable {S : Type*} [Fintype S] [DecidableEq S]

def required (r : ℝ) : ℝ := 6 / (phi * r) - 1 - r / (6 * (1 - r))

def beyond (d : Data (S := S)) (v e : S) : ℝ :=
  (∑ j ∈ Finset.univ.erase v, d.adj e j * d.g j) / d.g v

theorem forward (d : Data (S := S)) (v e : S) (he : d.adj v e = 1) :
    transition d v e = d.g v * d.g e / d.w v := by
  have hv : v ≠ e := by
    rintro rfl
    rw [d.adj_diag_zero] at he
    norm_num at he
  simp [transition, augmented, he, identity, hv]

theorem unit_exit (d : Data (S := S)) (v e : S) (he : d.adj v e = 1)
    (hi : transition d v e = vacuumExitRate d v / 6) :
    0 < vacuumExitRate d v ∧ vacuumExitRate d v < 1 := by
  letI : Nonempty S := ⟨v⟩
  have ht : 0 < transition d v e := by
    rw [forward d v e he]
    exact div_pos (mul_pos (d.g_pos v) (d.g_pos e)) (d.w_pos v)
  refine ⟨by linarith, ?_⟩
  rw [vacuumExitRate_eq_balanceHold]
  exact sub_lt_self _ (div_pos (pow_pos (d.g_pos v) 2) (d.w_pos v))

theorem neighbor_ratio (d : Data (S := S)) (v e : S) (he : d.adj v e = 1)
    (hi : transition d v e = vacuumExitRate d v / 6) :
    d.g e / d.g v = vacuumExitRate d v / (6 * (1 - vacuumExitRate d v)) := by
  letI : Nonempty S := ⟨v⟩
  have gv := d.g_pos v
  have wv := d.w_pos v
  rw [← div_div, ← hi, forward d v e he, vacuumExitRate_eq_balanceHold]
  rw [sub_sub_cancel]
  field_simp

theorem beyond_eq (d : Data (S := S)) (v e : S) (he : d.adj v e = 1)
    (hw : d.w v = phi * d.w e)
    (hi : transition d v e = vacuumExitRate d v / 6) :
    beyond d v e = required (vacuumExitRate d v) := by
  letI : Nonempty S := ⟨v⟩
  have hv := d.g_pos v
  have hg := d.g_pos e
  have hwpos := d.w_pos e
  have hr := (unit_exit d v e he hi).1
  have hp := phi_pos
  have hev := (d.adj_symm e v).trans he
  have hb := reverseRate_of_weightRatio d v e phi hw hi
  rw [forward d e v hev] at hb
  have h : 6 / (phi * vacuumExitRate d v) = d.w e / (d.g e * d.g v) := by
    field_simp at hb ⊢
    linarith
  have hs := d.balance e
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), hev, one_mul] at hs
  unfold required
  rw [← neighbor_ratio d v e he hi, h, ← hs]
  unfold beyond
  field_simp
  ring

theorem outward_positive (d : Data (S := S)) (v e : S)
    (h : ∃ j, j ≠ v ∧ 0 < d.adj e j) : 0 < beyond d v e := by
  obtain ⟨j,hj,hp⟩ := h
  apply div_pos _ (d.g_pos v)
  have hm : j ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
  exact lt_of_lt_of_le (mul_pos hp (d.g_pos j)) (Finset.single_le_sum
    (f := fun k => d.adj e k * d.g k) (fun k _ => mul_nonneg (d.adj_nonneg e k)
      (d.g_pos k).le) hm)

theorem loop_from_returns (d : Data (S := S)) (v e : S)
    (hw : d.w v = phi * d.w e)
    (hi : transition d v e = vacuumExitRate d v / 6) :
    loopDressedLatticeInverse (vacuumExitRate d v) =
      twoLoopLatticeInverse (bareStiffness + 2 * immediateReturnRate d v e) := by
  letI : Nonempty S := ⟨v⟩
  rw [immediateReturnRate_phi d v e hw hi]
  unfold loopDressedLatticeInverse vacuumLoopStiffnessShift
  congr 2
  ring

theorem required_decreases {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    required b < required a := by
  have hp := phi_pos
  have h₁ : 6 / (phi * b) < 6 / (phi * a) :=
    div_lt_div_of_pos_left (by norm_num) (mul_pos hp ha) (mul_lt_mul_of_pos_left hab hp)
  have h₂ : a / (6 * (1 - a)) < b / (6 * (1 - b)) := by
    rw [div_lt_div_iff₀ (by linarith : 0 < 6 * (1 - a)) (by linarith : 0 < 6 * (1 - b))]
    linarith
  unfold required
  linarith

end
end RecognitionPhysics.Derivation.Constants.ExitBalance
