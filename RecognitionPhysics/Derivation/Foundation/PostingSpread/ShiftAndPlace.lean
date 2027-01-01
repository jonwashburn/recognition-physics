import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open ComplexConjugate

variable {n : ℕ}

def place (i : Fin (n + 1)) : ℝ := (i : ℕ)

noncomputable def ip (u v : Fin (n + 1) → ℂ) : ℂ := ∑ i, conj (u i) * v i

noncomputable def count (ψ : Fin (n + 1) → ℂ) : ℝ := ∑ i, ‖ψ i‖ ^ 2

theorem count_eq_sum_normSq (ψ : Fin (n + 1) → ℂ) : count ψ = ∑ i, Complex.normSq (ψ i) := by
  unfold count
  exact Finset.sum_congr rfl (fun i _ => (Complex.normSq_eq_norm_sq (ψ i)).symm)

noncomputable def placeRead (ψ : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := fun i => (place i : ℂ) * ψ i

noncomputable def shift (ψ : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := Fin.cons (0 : ℂ) (fun j : Fin n => ψ j.castSucc)

noncomputable def shiftBack (ψ : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  Fin.snoc (α := fun _ => ℂ) (fun j : Fin n => ψ j.succ) 0

noncomputable def meanPlace (ψ : Fin (n + 1) → ℂ) : ℝ := ∑ i, place i * ‖ψ i‖ ^ 2

noncomputable def placeSpread (ψ : Fin (n + 1) → ℂ) : ℝ := ∑ i, (place i - meanPlace ψ) ^ 2 * ‖ψ i‖ ^ 2

noncomputable def shiftRead (ψ : Fin (n + 1) → ℂ) : ℂ := ip ψ (shift ψ)

noncomputable def turnSpreadSq (ψ : Fin (n + 1) → ℂ) : ℝ := (1 - ‖shiftRead ψ‖ ^ 2) / ‖shiftRead ψ‖ ^ 2

@[simp] theorem shift_zero (ψ : Fin (n + 1) → ℂ) : shift ψ 0 = 0 := by simp [shift]

@[simp] theorem shift_succ (ψ : Fin (n + 1) → ℂ) (j : Fin n) : shift ψ j.succ = ψ j.castSucc := by simp [shift]

@[simp] theorem shiftBack_last (ψ : Fin (n + 1) → ℂ) : shiftBack ψ (Fin.last n) = 0 := by simp [shiftBack]

@[simp] theorem shiftBack_castSucc (ψ : Fin (n + 1) → ℂ) (j : Fin n) : shiftBack ψ j.castSucc = ψ j.succ := by
  simp [shiftBack]

theorem place_succ (j : Fin n) : place j.succ = place j.castSucc + 1 := by
  simp [place]

theorem shift_commutator (ψ : Fin (n + 1) → ℂ) : placeRead (shift ψ) - shift (placeRead ψ) = shift ψ := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [placeRead]
  · simp only [Pi.sub_apply, placeRead, shift_succ, place_succ]
    push_cast
    ring

theorem shift_moves_place_by_one (ψ : Fin (n + 1) → ℂ) (j : Fin n) :
    placeRead (shift ψ) j.succ = shift (fun i => ((place i + 1 : ℝ) : ℂ) * ψ i) j.succ := by
  simp only [placeRead, shift_succ, place_succ]

theorem shiftBack_adjoint (u v : Fin (n + 1) → ℂ) : ip (shiftBack u) v = ip u (shift v) := by
  unfold ip
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp

theorem ip_conj (u v : Fin (n + 1) → ℂ) : ip u v = conj (ip v u) := by
  unfold ip
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])

theorem ip_self (ψ : Fin (n + 1) → ℂ) : ip ψ ψ = (count ψ : ℂ) := by
  unfold ip count
  push_cast
  exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring)

theorem ip_sub_mul (u a ψ : Fin (n + 1) → ℂ) (c : ℂ) :
    ip u (fun i => a i - c * ψ i) = ip u a - c * ip u ψ := by
  unfold ip
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem sub_mul_ip (a ψ u : Fin (n + 1) → ℂ) (c : ℂ) :
    ip (fun i => a i - c * ψ i) u = ip a u - conj c * ip ψ u := by
  unfold ip
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_sub, map_mul]; ring)

theorem count_nonneg (ψ : Fin (n + 1) → ℂ) : 0 ≤ count ψ := Finset.sum_nonneg (fun i _ => by positivity)

theorem count_shift_le (ψ : Fin (n + 1) → ℂ) : count (shift ψ) ≤ count ψ := by
  unfold count
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun i => ‖ψ i‖ ^ 2)]
  simp only [shift_zero, shift_succ, norm_zero]
  have : 0 ≤ ‖ψ (Fin.last n)‖ ^ 2 := by positivity
  linarith

theorem count_shiftBack_le (ψ : Fin (n + 1) → ℂ) : count (shiftBack ψ) ≤ count ψ := by
  unfold count
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun i => ‖ψ i‖ ^ 2)]
  simp only [shiftBack_last, shiftBack_castSucc, norm_zero]
  have : 0 ≤ ‖ψ 0‖ ^ 2 := by positivity
  linarith

theorem norm_ip_sq_le (u v : Fin (n + 1) → ℂ) : ‖ip u v‖ ^ 2 ≤ count u * count v := by
  have h1 : ‖ip u v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    unfold ip
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)))
    rw [norm_mul, RCLike.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h0 : 0 ≤ ‖ip u v‖ := norm_nonneg _
  unfold count
  nlinarith

theorem count_sub_along {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) (a : Fin (n + 1) → ℂ) :
    count (fun i => a i - ip ψ a * ψ i) = count a - ‖ip ψ a‖ ^ 2 := by
  set c := ip ψ a with hc
  have hsum : (∑ i, a i * conj (c * ψ i)) = conj c * c := by
    have : (∑ i, a i * conj (c * ψ i)) = conj c * ∑ i, conj (ψ i) * a i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [map_mul]; ring)
    rw [this, hc]
    rfl
  have hre : (∑ i, (a i * conj (c * ψ i)).re) = ‖c‖ ^ 2 := by
    rw [← Complex.re_sum, hsum, Complex.conj_mul']
    norm_cast
  have hψ' : (∑ i, ‖ψ i‖ ^ 2) = 1 := hψ
  unfold count
  have hpt : ∀ i, ‖a i - c * ψ i‖ ^ 2 = ‖a i‖ ^ 2 + ‖c‖ ^ 2 * ‖ψ i‖ ^ 2 - 2 * (a i * conj (c * ψ i)).re := by
    intro i
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      norm_mul]
    ring
  simp only [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hre, hψ']
  ring

theorem ip_placeRead (ψ : Fin (n + 1) → ℂ) : ip ψ (placeRead ψ) = (meanPlace ψ : ℂ) := by
  unfold ip placeRead meanPlace
  push_cast
  exact Finset.sum_congr rfl (fun i _ => by
    rw [mul_left_comm, Complex.conj_mul'])

noncomputable def centred (ψ : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  fun i => ((place i - meanPlace ψ : ℝ) : ℂ) * ψ i

theorem count_centred (ψ : Fin (n + 1) → ℂ) : count (centred ψ) = placeSpread ψ := by
  unfold count centred placeSpread
  exact Finset.sum_congr rfl (fun i _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs])

theorem ip_self_centred {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) : ip ψ (centred ψ) = 0 := by
  have h1 : ip ψ (centred ψ) = ip ψ (placeRead ψ) - (meanPlace ψ : ℂ) * ip ψ ψ := by
    unfold ip centred placeRead
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by push_cast; ring)
  rw [h1, ip_placeRead, ip_self, hψ]
  simp

theorem centred_commutator_pt (ψ : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    conj (centred ψ i) * shift ψ i - conj (ψ i) * shift (centred ψ) i = conj (ψ i) * shift ψ i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp only [shift_succ, centred, map_mul, Complex.conj_ofReal, place_succ]
    push_cast
    ring

theorem centred_commutator (ψ : Fin (n + 1) → ℂ) :
    ip (centred ψ) (shift ψ) - ip (shiftBack ψ) (centred ψ) = shiftRead ψ := by
  rw [shiftBack_adjoint]
  unfold ip shiftRead
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => centred_commutator_pt ψ i)

theorem norm_shiftRead_le_one {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) : ‖shiftRead ψ‖ ≤ 1 := by
  have h := norm_ip_sq_le ψ (shift ψ)
  have hs := count_shift_le ψ
  rw [hψ, one_mul] at h
  have : ‖shiftRead ψ‖ ^ 2 ≤ 1 := h.trans (hψ ▸ hs)
  nlinarith [norm_nonneg (shiftRead ψ)]

theorem spread_law {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) :
    ‖shiftRead ψ‖ ^ 2 ≤ 4 * placeSpread ψ * (1 - ‖shiftRead ψ‖ ^ 2) := by
  set τ := shiftRead ψ with hτ
  set u := centred ψ
  set v : Fin (n + 1) → ℂ := fun i => shift ψ i - ip ψ (shift ψ) * ψ i
  set w : Fin (n + 1) → ℂ := fun i => shiftBack ψ i - ip ψ (shiftBack ψ) * ψ i
  have hτv : ip ψ (shift ψ) = τ := rfl
  have hτw : ip ψ (shiftBack ψ) = conj τ := by rw [ip_conj, shiftBack_adjoint]; rfl
  have hu0 : ip ψ u = 0 := ip_self_centred hψ
  have hu0' : ip u ψ = 0 := by rw [ip_conj, hu0, map_zero]

  have huv : ip u v = ip u (shift ψ) := by
    have : ip u v = ip u (shift ψ) - ip ψ (shift ψ) * ip u ψ := ip_sub_mul u (shift ψ) ψ _
    rw [this, hu0', mul_zero, sub_zero]
  have hwu : ip w u = ip (shiftBack ψ) u := by
    have : ip w u = ip (shiftBack ψ) u - conj (ip ψ (shiftBack ψ)) * ip ψ u := sub_mul_ip (shiftBack ψ) ψ u _
    rw [this, hu0, mul_zero, sub_zero]
  have hkey : τ = ip u v - ip w u := by rw [huv, hwu]; exact (centred_commutator ψ).symm

  have hU : count u = placeSpread ψ := count_centred ψ
  have hV : count v ≤ 1 - ‖τ‖ ^ 2 := by
    calc count v = count (shift ψ) - ‖ip ψ (shift ψ)‖ ^ 2 := count_sub_along hψ (shift ψ)
      _ ≤ 1 - ‖τ‖ ^ 2 := by rw [hτv]; linarith [count_shift_le ψ]
  have hW : count w ≤ 1 - ‖τ‖ ^ 2 := by
    calc count w = count (shiftBack ψ) - ‖ip ψ (shiftBack ψ)‖ ^ 2 := count_sub_along hψ (shiftBack ψ)
      _ ≤ 1 - ‖τ‖ ^ 2 := by rw [hτw, RCLike.norm_conj]; linarith [count_shiftBack_le ψ]
  have hUn : 0 ≤ count u := count_nonneg u
  have hA := norm_ip_sq_le u v
  have hB := norm_ip_sq_le w u
  have hA' : ‖ip u v‖ ^ 2 ≤ count u * (1 - ‖τ‖ ^ 2) := hA.trans (mul_le_mul_of_nonneg_left hV hUn)
  have hB' : ‖ip w u‖ ^ 2 ≤ count u * (1 - ‖τ‖ ^ 2) := by
    have := hB.trans (mul_le_mul_of_nonneg_right hW hUn)
    linarith
  have htri : ‖τ‖ ≤ ‖ip u v‖ + ‖ip w u‖ := by
    rw [hkey]; exact norm_sub_le _ _
  have h0 : 0 ≤ ‖τ‖ := norm_nonneg _
  have ha0 : 0 ≤ ‖ip u v‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖ip w u‖ := norm_nonneg _
  rw [← hU]
  nlinarith [sq_nonneg (‖ip u v‖ - ‖ip w u‖), mul_le_mul htri htri h0 (add_nonneg ha0 hb0)]

theorem spread_product {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) (hτ : shiftRead ψ ≠ 0) :
    1 / 4 ≤ placeSpread ψ * turnSpreadSq ψ := by
  have hl := spread_law hψ
  have hp : 0 < ‖shiftRead ψ‖ ^ 2 := by positivity
  unfold turnSpreadSq
  rw [mul_div_assoc', le_div_iff₀ hp]
  linarith

noncomputable def oneCell (c : Fin (n + 1)) : Fin (n + 1) → ℂ := fun i => if i = c then 1 else 0

theorem oneCell_count (c : Fin (n + 1)) : count (oneCell c) = 1 := by
  unfold count oneCell
  simp [apply_ite]

theorem oneCell_meanPlace (c : Fin (n + 1)) : meanPlace (oneCell c) = place c := by
  unfold meanPlace oneCell
  simp [apply_ite]

theorem oneCell_placeSpread (c : Fin (n + 1)) : placeSpread (oneCell c) = 0 := by
  unfold placeSpread
  rw [oneCell_meanPlace]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases h : i = c
  · subst h; simp
  · simp [oneCell, h]

theorem oneCell_shiftRead (c : Fin (n + 1)) : shiftRead (oneCell c) = 0 := by
  unfold shiftRead ip
  refine Finset.sum_eq_zero (fun i _ => ?_)
  by_cases h : i = c
  · subst h
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp only [shift_succ, oneCell]
      have : j.castSucc ≠ j.succ := fun h => by simp [Fin.ext_iff] at h
      simp [this]
  · simp [oneCell, h]

theorem borrowed_law_false (F : (Fin (n + 1) → ℂ) → ℝ) :
    ¬ ∀ ψ : Fin (n + 1) → ℂ, count ψ = 1 → 1 / 2 ≤ Real.sqrt (placeSpread ψ) * F ψ := by
  intro h
  have := h (oneCell 0) (oneCell_count 0)
  rw [oneCell_placeSpread, Real.sqrt_zero, zero_mul] at this
  norm_num at this

theorem spread_law_oneCell (c : Fin (n + 1)) :
    ‖shiftRead (oneCell c)‖ ^ 2 = 0 ∧ placeSpread (oneCell c) = 0 :=
  ⟨by rw [oneCell_shiftRead]; simp, oneCell_placeSpread c⟩

theorem no_borrowed_commutator {N : ℕ} (hN : 0 < N) (X K : Matrix (Fin N) (Fin N) ℂ) :
    X * K - K * X ≠ Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  intro h
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self, Matrix.trace_smul, Matrix.trace_one] at ht
  simp only [Fintype.card_fin, smul_eq_mul] at ht
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  exact mul_ne_zero Complex.I_ne_zero this ht.symm

theorem closed_ring_has_no_place_read {N : ℕ} (hN : 0 < N) (X S S' : Matrix (Fin N) (Fin N) ℂ) (hS : S' * S = 1) :
    S' * X * S ≠ X + 1 := by
  intro h
  have ht := congrArg Matrix.trace h
  have hSS : S * S' = 1 := Matrix.mul_eq_one_comm.mp hS
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hSS, Matrix.mul_one, Matrix.trace_add,
    Matrix.trace_one] at ht
  simp only [Fintype.card_fin] at ht
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  exact this (by linear_combination -ht)

end RecognitionPhysics.Derivation.Foundation.PostingSpread
