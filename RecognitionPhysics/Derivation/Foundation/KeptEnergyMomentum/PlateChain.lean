import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.PlateExchange

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Filter Topology

noncomputable section

def chainG (lam : ℝ) (x : ℤ) : ℝ := lam ^ x.natAbs / (lam⁻¹ - lam)

theorem chain_den_pos (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) : 0 < lam⁻¹ - lam := by
  have : 1 < lam⁻¹ := by rw [lt_inv_comm₀ (by norm_num) h0, inv_one]; exact h1
  linarith

theorem chain_green (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (x : ℤ) :
    (lam + lam⁻¹) * chainG lam x - chainG lam (x + 1) - chainG lam (x - 1) = if x = 0 then 1 else 0 := by
  have hd := chain_den_pos lam h0 h1
  have hl : lam ≠ 0 := h0.ne'
  have h2 : (1 : ℝ) - lam ^ 2 ≠ 0 := by nlinarith
  unfold chainG
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [Nat.cast_zero, Int.natAbs_zero, pow_zero, zero_add, zero_sub, Int.natAbs_one, Int.natAbs_neg, pow_one,
        if_true]
      field_simp
      ring
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e1 : ((((j + 1 : ℕ) : ℤ)).natAbs) = j + 1 := Int.natAbs_natCast _
      have e2 : ((((j + 1 : ℕ) : ℤ) + 1).natAbs) = j + 2 := by
        rw [show (((j + 1 : ℕ) : ℤ) + 1) = ((j + 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      have e3 : ((((j + 1 : ℕ) : ℤ) - 1).natAbs) = j := by
        rw [show (((j + 1 : ℕ) : ℤ) - 1) = ((j : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      have hne : ((j + 1 : ℕ) : ℤ) ≠ 0 := by positivity
      rw [e1, e2, e3, if_neg hne]
      field_simp
      ring
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [Nat.cast_zero, neg_zero, Int.natAbs_zero, pow_zero, zero_add, zero_sub, Int.natAbs_one, Int.natAbs_neg,
        pow_one, if_true]
      field_simp
      ring
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have e1 : ((-((j + 1 : ℕ) : ℤ)).natAbs) = j + 1 := by rw [Int.natAbs_neg, Int.natAbs_natCast]
      have e2 : ((-((j + 1 : ℕ) : ℤ) + 1).natAbs) = j := by
        rw [show (-((j + 1 : ℕ) : ℤ) + 1) = -((j : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
      have e3 : ((-((j + 1 : ℕ) : ℤ) - 1).natAbs) = j + 2 := by
        rw [show (-((j + 1 : ℕ) : ℤ) - 1) = -((j + 2 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
      have hne : -((j + 1 : ℕ) : ℤ) ≠ 0 := by
        have : (0 : ℤ) < ((j + 1 : ℕ) : ℤ) := by positivity
        omega
      rw [e1, e2, e3, if_neg hne]
      field_simp
      ring

theorem chain_bounded_unique (lam : ℝ) (h0 : 0 < lam) (h1 : lam < 1) (H : ℤ → ℝ)
    (hH : ∀ x, (lam + lam⁻¹) * H x - H (x + 1) - H (x - 1) = 0) (M : ℝ) (hM : ∀ x, |H x| ≤ M) : ∀ x, H x = 0 := by
  have hl : lam ≠ 0 := h0.ne'
  set u : ℤ → ℝ := fun x => H (x + 1) - lam * H x with hu
  have hstep : ∀ x, u x = lam⁻¹ * u (x - 1) := by
    intro x
    simp only [hu, sub_add_cancel]
    have e : H (x + 1) = (lam + lam⁻¹) * H x - H (x - 1) := by linarith [hH x]
    rw [e]
    field_simp
    ring

  have hup : ∀ k : ℕ, u k = lam⁻¹ ^ k * u 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hstep, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by push_cast; ring, ih, pow_succ]
      ring
  have hub : ∀ x, |u x| ≤ (1 + lam) * M := by
    intro x
    simp only [hu]
    calc |H (x + 1) - lam * H x| ≤ |H (x + 1)| + |lam * H x| := abs_sub _ _
      _ = |H (x + 1)| + lam * |H x| := by rw [abs_mul, abs_of_pos h0]
      _ ≤ M + lam * M := by gcongr; exact hM _; exact hM _
      _ = (1 + lam) * M := by ring
  have hu0 : u 0 = 0 := by
    by_contra hne
    have hgt : 1 < lam⁻¹ := by rw [lt_inv_comm₀ (by norm_num) h0, inv_one]; exact h1
    have htend : Tendsto (fun k : ℕ => lam⁻¹ ^ k * |u 0|) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (abs_pos.2 hne)
    obtain ⟨k, hk⟩ := (htend.eventually (eventually_gt_atTop ((1 + lam) * M))).exists
    have := hub k
    rw [hup k, abs_mul, abs_of_pos (pow_pos (inv_pos.2 h0) k)] at this
    linarith
  have hu_all : ∀ x, u x = 0 := by
    intro x
    induction x using Int.induction_on with
    | zero => exact hu0
    | succ k ih =>
      rw [hstep, show (k : ℤ) + 1 - 1 = k by ring, ih, mul_zero]
    | pred k ih =>
      have h := hstep (-(k : ℤ))
      rw [ih, show -(k : ℤ) - 1 = -(k : ℤ) - 1 by ring] at h
      rcases mul_eq_zero.1 h.symm with h' | h'
      · exact absurd h' (inv_ne_zero hl)
      · exact h'

  have hrec : ∀ x, H (x + 1) = lam * H x := fun x => by have := hu_all x; simp only [hu] at this; linarith
  have hdown : ∀ k : ℕ, H 0 = lam ^ k * H (-(k : ℤ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := hrec (-((k + 1 : ℕ) : ℤ))
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring] at this
      rw [ih, this, pow_succ]
      ring
  have hH0 : H 0 = 0 := by
    by_contra hne
    have hgt : 1 < lam⁻¹ := by rw [lt_inv_comm₀ (by norm_num) h0, inv_one]; exact h1
    have htend : Tendsto (fun k : ℕ => lam⁻¹ ^ k * |H 0|) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_const (abs_pos.2 hne)
    obtain ⟨k, hk⟩ := (htend.eventually (eventually_gt_atTop M)).exists
    have hk2 := hM (-(k : ℤ))
    have e : H (-(k : ℤ)) = lam⁻¹ ^ k * H 0 := by
      rw [hdown k, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hl, one_pow, one_mul]
    rw [e, abs_mul, abs_of_pos (pow_pos (inv_pos.2 h0) k)] at hk2
    linarith
  have hup2 : ∀ k : ℕ, H k = lam ^ k * H 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, hrec, ih, pow_succ]
      ring
  intro x
  rcases Int.eq_nat_or_neg x with ⟨k, rfl | rfl⟩
  · rw [hup2, hH0, mul_zero]
  · have := hdown k
    rw [hH0] at this
    rcases mul_eq_zero.1 this.symm with h' | h'
    · exact absurd h' (pow_ne_zero _ hl)
    · exact h'

theorem chain_response_ratio (lam : ℝ) (d : ℕ) : chainG lam d = chainG lam 0 * lam ^ d := by
  unfold chainG
  rw [Int.natAbs_natCast, Int.natAbs_zero, pow_zero]
  ring

theorem chain_exchange (lam va vb : ℝ) (d : ℕ) (ha : 1 + chainG lam 0 * va ≠ 0) (hb : 1 + chainG lam 0 * vb ≠ 0) :
    (1 + chainG lam 0 * va) * (1 + chainG lam 0 * vb) - chainG lam d * chainG lam d * va * vb =
      (1 + chainG lam 0 * va) * (1 + chainG lam 0 * vb) *
        (1 - (chainG lam 0 * va / (1 + chainG lam 0 * va)) * (chainG lam 0 * vb / (1 + chainG lam 0 * vb)) *
          lam ^ (2 * d)) := by
  rw [chain_response_ratio lam d]
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
