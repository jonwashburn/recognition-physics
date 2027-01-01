import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.ShiftAndPlace

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open ComplexConjugate

variable {n : ℕ}

noncomputable def w (M : ℕ) (t : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t / M)

theorem w_add (M : ℕ) (a b : ℤ) : w M (a + b) = w M a * w M b := by
  unfold w
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem w_conj (M : ℕ) (t : ℤ) : conj (w M t) = w M (-t) := by
  unfold w
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_natCast, map_ofNat]
  push_cast
  ring

theorem w_mul (M : ℕ) (j : ℕ) (d : ℤ) : w M (j * d) = w M d ^ j := by
  unfold w
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem w_ne_one {M : ℕ} (hM : 0 < M) {d : ℤ} (hd0 : d ≠ 0) (hd : |d| < M) : w M d ≠ 1 := by
  intro h
  unfold w at h
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 h
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hdN : (d : ℂ) = N * M := by
    field_simp at hN
    rw [hN]; ring
  have hdN' : d = N * M := by exact_mod_cast hdN
  rcases lt_trichotomy N 0 with hN0 | hN0 | hN0
  · have : N * (M : ℤ) ≤ -M := by nlinarith
    rw [abs_lt] at hd; omega
  · subst hN0; simp at hdN'; exact hd0 hdN'
  · have : (M : ℤ) ≤ N * M := by nlinarith
    rw [abs_lt] at hd; omega

theorem w_pow_M {M : ℕ} (hM : 0 < M) (d : ℤ) : w M d ^ M = 1 := by
  rw [← w_mul]
  unfold w
  rw [Complex.exp_eq_one_iff]
  refine ⟨d, ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  field_simp

theorem phase_sum {M : ℕ} (hM : 0 < M) (d : ℤ) (hd : |d| < M) :
    ∑ j : Fin M, w M ((j : ℕ) * d) = if d = 0 then (M : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => w M ((j : ℕ) * d))]
  split_ifs with h0
  · subst h0; simp [w]
  · simp only [w_mul]
    rw [geom_sum_eq (w_ne_one hM h0 hd), w_pow_M hM, sub_self, zero_div]

noncomputable def turnRead (M : ℕ) (ψ : Fin (n + 1) → ℂ) (j : Fin M) : ℂ :=
  ∑ m : Fin (n + 1), ψ m * w M (-((j : ℕ) * (m : ℕ) : ℤ))

noncomputable def turnWeight (M : ℕ) (ψ : Fin (n + 1) → ℂ) (j : Fin M) : ℝ := ‖turnRead M ψ j‖ ^ 2 / M

theorem turn_lag (M : ℕ) (hM : 0 < M) (ψ : Fin (n + 1) → ℂ) (s : ℤ) (hs : ∀ l m : Fin (n + 1),
    |((l : ℕ) : ℤ) - (m : ℕ) - s| < M) :
    ∑ j : Fin M, ((‖turnRead M ψ j‖ ^ 2 : ℝ) : ℂ) * w M (-((j : ℕ) * s)) =
      M * ∑ l : Fin (n + 1), ∑ m : Fin (n + 1),
        if ((l : ℕ) : ℤ) - (m : ℕ) - s = 0 then conj (ψ l) * ψ m else 0 := by
  have hpt : ∀ j : Fin M, ((‖turnRead M ψ j‖ ^ 2 : ℝ) : ℂ) * w M (-((j : ℕ) * s)) =
      ∑ l : Fin (n + 1), ∑ m : Fin (n + 1),
        conj (ψ l) * ψ m * w M ((j : ℕ) * (((l : ℕ) : ℤ) - (m : ℕ) - s)) := by
    intro j
    push_cast
    rw [← Complex.conj_mul']
    unfold turnRead
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [map_mul, w_conj]
    have : w M ((j : ℕ) * (((l : ℕ) : ℤ) - (m : ℕ) - s)) =
        w M (- -((j : ℕ) * (l : ℕ) : ℤ)) * w M (-((j : ℕ) * (m : ℕ) : ℤ)) * w M (-((j : ℕ) * s)) := by
      rw [← w_add, ← w_add]
      congr 1
      ring
    rw [this]
    ring
  rw [Finset.sum_congr rfl (fun j _ => hpt j), Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [← Finset.mul_sum, phase_sum hM _ (hs l m)]
  split_ifs <;> ring

theorem turn_weights_sum {M : ℕ} (hM : n < M) (ψ : Fin (n + 1) → ℂ) : ∑ j, turnWeight M ψ j = count ψ := by
  have hM0 : 0 < M := by omega
  have hs : ∀ l m : Fin (n + 1), |((l : ℕ) : ℤ) - (m : ℕ) - 0| < M := by
    intro l m
    have := l.isLt; have := m.isLt
    rw [abs_lt]; constructor <;> omega
  have h := turn_lag M hM0 ψ 0 hs
  simp only [mul_zero, neg_zero, sub_zero] at h
  have hw0 : w M 0 = 1 := by simp [w]
  simp only [hw0, mul_one] at h
  have hdiag : ∀ l : Fin (n + 1), (∑ m : Fin (n + 1),
      if ((l : ℕ) : ℤ) - (m : ℕ) = 0 then conj (ψ l) * ψ m else 0) = conj (ψ l) * ψ l := by
    intro l
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hml
      have : ((l : ℕ) : ℤ) - (m : ℕ) ≠ 0 := by
        intro h0; apply hml; ext; omega
      simp [this]
    · simp
  simp only [hdiag] at h
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hc : (∑ l, conj (ψ l) * ψ l) = (count ψ : ℂ) := by
    unfold count; push_cast
    exact Finset.sum_congr rfl (fun l _ => Complex.conj_mul' _)
  rw [hc] at h
  unfold turnWeight
  rw [← Finset.sum_div, div_eq_iff (by exact_mod_cast hM0.ne')]
  have : ((∑ j : Fin M, ‖turnRead M ψ j‖ ^ 2 : ℝ) : ℂ) = (count ψ * M : ℝ) := by
    rw [Complex.ofReal_sum, h]; push_cast; ring
  exact_mod_cast this

theorem turn_mean_shift {M : ℕ} (hM : n + 1 < M) (ψ : Fin (n + 1) → ℂ) :
    ∑ j : Fin M, (turnWeight M ψ j : ℂ) * w M (-((j : ℕ) : ℤ)) = shiftRead ψ := by
  have hM0 : 0 < M := by omega
  have hs : ∀ l m : Fin (n + 1), |((l : ℕ) : ℤ) - (m : ℕ) - 1| < M := by
    intro l m
    have := l.isLt; have := m.isLt
    rw [abs_lt]; constructor <;> omega
  have h := turn_lag M hM0 ψ 1 hs
  simp only [mul_one] at h
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hlhs : ∑ j : Fin M, (turnWeight M ψ j : ℂ) * w M (-((j : ℕ) : ℤ)) =
      (∑ j : Fin M, ((‖turnRead M ψ j‖ ^ 2 : ℝ) : ℂ) * w M (-((j : ℕ) : ℤ))) / M := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold turnWeight; push_cast; ring
  rw [hlhs, h, mul_div_cancel_left₀ _ hM']

  unfold shiftRead ip
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · rw [shift_zero, mul_zero]
    refine Finset.sum_eq_zero (fun m _ => ?_)
    have : ((((0 : Fin (n + 1)) : ℕ) : ℤ) - (m : ℕ) - 1) ≠ 0 := by rw [Fin.val_zero]; omega
    rw [if_neg this]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [shift_succ, Finset.sum_eq_single j.castSucc]
    · simp
    · intro m _ hm
      have : (((j.succ : Fin (n + 1)) : ℕ) : ℤ) - (m : ℕ) - 1 ≠ 0 := by
        intro h0; apply hm; ext; rw [Fin.val_succ] at h0; rw [Fin.val_castSucc]; push_cast at h0; omega
      rw [if_neg this]
    · simp

theorem one_sub_half_le_norm {M : ℕ} (p r : Fin M → ℝ) (c : ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1) :
    1 - (∑ j, p j * (r j - c) ^ 2) / 2 ≤ ‖∑ j, (p j : ℂ) * Complex.exp (-(r j : ℂ) * Complex.I)‖ := by
  set τ := ∑ j, (p j : ℂ) * Complex.exp (-(r j : ℂ) * Complex.I)
  have hre : (Complex.exp ((c : ℂ) * Complex.I) * τ).re = ∑ j, p j * Real.cos (r j - c) := by
    simp only [τ, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have : Complex.exp ((c : ℂ) * Complex.I) * ((p j : ℂ) * Complex.exp (-(r j : ℂ) * Complex.I)) =
        (p j : ℂ) * Complex.exp (((c - r j : ℝ) : ℂ) * Complex.I) := by
      rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf
    rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← Real.cos_neg]
    ring_nf
  have hle : (Complex.exp ((c : ℂ) * Complex.I) * τ).re ≤ ‖τ‖ := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hcos : ∀ j, p j * (1 - (r j - c) ^ 2 / 2) ≤ p j * Real.cos (r j - c) :=
    fun j => mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos) (hp j)
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcos j)
  have hexp : ∑ j, p j * (1 - (r j - c) ^ 2 / 2) = (∑ j, p j) - (∑ j, p j * (r j - c) ^ 2) / 2 := by
    rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h1] at hexp
  linarith

theorem one_sub_sq_le_turnVar {M : ℕ} (p r : Fin M → ℝ) (c : ℝ) (hp : ∀ j, 0 ≤ p j) (h1 : ∑ j, p j = 1) :
    1 - ‖∑ j, (p j : ℂ) * Complex.exp (-(r j : ℂ) * Complex.I)‖ ^ 2 ≤ ∑ j, p j * (r j - c) ^ 2 := by
  have h := one_sub_half_le_norm p r c hp h1
  set t := ‖∑ j, (p j : ℂ) * Complex.exp (-(r j : ℂ) * Complex.I)‖
  nlinarith [sq_nonneg (1 - t)]

def IsTurnRep (M : ℕ) (r : Fin M → ℝ) : Prop :=
  ∀ j : Fin M, Complex.exp (-(r j : ℂ) * Complex.I) = w M (-((j : ℕ) : ℤ))

theorem canonical_rep (M : ℕ) : IsTurnRep M (fun j => 2 * Real.pi * (j : ℕ) / M) := by
  intro j
  unfold w
  congr 1
  push_cast
  ring

noncomputable def turnVar (M : ℕ) (ψ : Fin (n + 1) → ℂ) (r : Fin M → ℝ) (c : ℝ) : ℝ :=
  ∑ j, turnWeight M ψ j * (r j - c) ^ 2

theorem long_wave_half {M : ℕ} (hM : n + 1 < M) {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) (r : Fin M → ℝ)
    (hr : IsTurnRep M r) (c : ℝ) :
    ‖shiftRead ψ‖ ^ 2 / 4 ≤ placeSpread ψ * turnVar M ψ r c ∧ 1 - turnVar M ψ r c / 2 ≤ ‖shiftRead ψ‖ ∧
      (turnVar M ψ r c ≤ 2 → (1 - turnVar M ψ r c / 2) ^ 2 / 4 ≤ placeSpread ψ * turnVar M ψ r c) := by
  have hp : ∀ j, 0 ≤ turnWeight M ψ j := fun j => by unfold turnWeight; positivity
  have h1 : ∑ j, turnWeight M ψ j = 1 := by rw [turn_weights_sum (by omega) ψ, hψ]
  have hτ : ∑ j, (turnWeight M ψ j : ℂ) * Complex.exp (-(r j : ℂ) * Complex.I) = shiftRead ψ := by
    rw [← turn_mean_shift hM ψ]
    exact Finset.sum_congr rfl (fun j _ => by rw [hr j])
  have hA := one_sub_sq_le_turnVar (turnWeight M ψ) r c hp h1
  have hB := one_sub_half_le_norm (turnWeight M ψ) r c hp h1
  rw [hτ] at hA hB
  have hlaw := spread_law hψ
  have hX : 0 ≤ placeSpread ψ := by
    rw [← count_centred]; exact count_nonneg _
  have h1' : ‖shiftRead ψ‖ ^ 2 / 4 ≤ placeSpread ψ * turnVar M ψ r c := by
    unfold turnVar
    have := mul_le_mul_of_nonneg_left hA hX
    nlinarith
  refine ⟨h1', hB, fun hV => ?_⟩
  have h0 : 0 ≤ 1 - turnVar M ψ r c / 2 := by linarith
  have hsq : (1 - turnVar M ψ r c / 2) ^ 2 ≤ ‖shiftRead ψ‖ ^ 2 := pow_le_pow_left₀ h0 hB 2
  linarith

end RecognitionPhysics.Derivation.Foundation.PostingSpread
