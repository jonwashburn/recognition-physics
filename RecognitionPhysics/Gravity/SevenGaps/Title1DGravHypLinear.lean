import Mathlib

namespace RecognitionPhysics.Gravity.SevenGaps.Title1DGravHypLinear

open Matrix Complex Finset

set_option autoImplicit false

noncomputable section

variable {n : ℕ}

def nsq (w : Fin n → ℂ) : ℝ := ∑ i, ‖w i‖ ^ 2

def ip (x y : Fin n → ℂ) : ℂ := ∑ i, star (x i) * y i

def cx (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℂ := A.map (fun r => (r : ℂ))

theorem nsq_nonneg (w : Fin n → ℂ) : 0 ≤ nsq w :=
  Finset.sum_nonneg fun i _ => by positivity

theorem nsq_zero_iff (w : Fin n → ℂ) : nsq w = 0 ↔ w = 0 := by
  constructor
  · intro h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h
    funext i
    have := h' i (Finset.mem_univ i)
    simpa using this
  · rintro rfl
    simp [nsq]

theorem ip_self (w : Fin n → ℂ) : ip w w = (nsq w : ℂ) := by
  unfold ip nsq
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

theorem norm_ip_le (x y : Fin n → ℂ) {t : ℝ} (ht : 0 < t) :
    ‖ip x y‖ ≤ (t * nsq x + nsq y / t) / 2 := by
  unfold ip nsq
  calc ‖∑ i, star (x i) * y i‖ ≤ ∑ i, ‖star (x i) * y i‖ := norm_sum_le _ _
    _ = ∑ i, ‖x i‖ * ‖y i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_star]
    _ ≤ ∑ i, (t * ‖x i‖ ^ 2 + ‖y i‖ ^ 2 / t) / 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hk : (t * ‖x i‖ ^ 2 + ‖y i‖ ^ 2 / t) / 2 - ‖x i‖ * ‖y i‖ =
            (t * ‖x i‖ - ‖y i‖) ^ 2 / (2 * t) := by
          field_simp
          ring
        have hp : 0 ≤ (t * ‖x i‖ - ‖y i‖) ^ 2 / (2 * t) := by positivity
        linarith
    _ = (t * ∑ i, ‖x i‖ ^ 2 + (∑ i, ‖y i‖ ^ 2) / t) / 2 := by
        rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Finset.sum_div]

theorem nsq_add_le (x y : Fin n → ℂ) : nsq (x + y) ≤ 2 * nsq x + 2 * nsq y := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  have h := norm_add_le (x i) (y i)
  have h0 : 0 ≤ ‖x i + y i‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖x i‖ - ‖y i‖), norm_nonneg (x i), norm_nonneg (y i)]

theorem nsq_smul (a : ℂ) (w : Fin n → ℂ) : nsq (a • w) = ‖a‖ ^ 2 * nsq w := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [norm_mul, mul_pow]

theorem nsq_mulVec_le (C : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    nsq (C *ᵥ w) ≤ (∑ i, ∑ j, ‖C i j‖ ^ 2) * nsq w := by
  unfold nsq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : ‖(C *ᵥ w) i‖ ≤ ∑ j, ‖C i j‖ * ‖w j‖ := by
    simp only [Matrix.mulVec, dotProduct]
    calc ‖∑ j, C i j * w j‖ ≤ ∑ j, ‖C i j * w j‖ := norm_sum_le _ _
      _ = ∑ j, ‖C i j‖ * ‖w j‖ := by simp [norm_mul]
  have h2 : (∑ j, ‖C i j‖ * ‖w j‖) ^ 2 ≤ (∑ j, ‖C i j‖ ^ 2) * ∑ j, ‖w j‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h0 : 0 ≤ ‖(C *ᵥ w) i‖ := norm_nonneg _
  calc ‖(C *ᵥ w) i‖ ^ 2 ≤ (∑ j, ‖C i j‖ * ‖w j‖) ^ 2 := by gcongr
    _ ≤ _ := h2

theorem frob_le_of_entry (C : Matrix (Fin n) (Fin n) ℂ) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i j, ‖C i j‖ ≤ e) : (∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ (n : ℝ) ^ 2 * e ^ 2 := by
  calc (∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ ∑ _i : Fin n, ∑ _j : Fin n, e ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        have := h i j
        gcongr
    _ = (n : ℝ) ^ 2 * e ^ 2 := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem nsq_eq_dot (w : Fin n → ℂ) :
    nsq w = (fun i => (w i).re) ⬝ᵥ (fun i => (w i).re) + (fun i => (w i).im) ⬝ᵥ (fun i => (w i).im) := by
  unfold nsq
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.sq_norm, Complex.normSq_apply]

theorem cx_mulVec_re (C : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) (i : Fin n) :
    ((cx C *ᵥ w) i).re = (C *ᵥ fun j => (w j).re) i := by
  simp [cx, Matrix.mulVec, dotProduct, Complex.re_sum]

theorem cx_mulVec_im (C : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) (i : Fin n) :
    ((cx C *ᵥ w) i).im = (C *ᵥ fun j => (w j).im) i := by
  simp [cx, Matrix.mulVec, dotProduct, Complex.im_sum]

theorem nsq_cx_mulVec (C : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    nsq (cx C *ᵥ w) = (C *ᵥ fun j => (w j).re) ⬝ᵥ (C *ᵥ fun j => (w j).re) +
      (C *ᵥ fun j => (w j).im) ⬝ᵥ (C *ᵥ fun j => (w j).im) := by
  rw [nsq_eq_dot]
  congr 1
  · simp only [dotProduct, cx_mulVec_re]
  · simp only [dotProduct, cx_mulVec_im]

theorem ip_cx_mulVec (C : Matrix (Fin n) (Fin n) ℝ) (hC : Cᵀ = C) (w : Fin n → ℂ) :
    ip w (cx C *ᵥ w) = (((fun i => (w i).re) ⬝ᵥ (C *ᵥ fun i => (w i).re) +
      (fun i => (w i).im) ⬝ᵥ (C *ᵥ fun i => (w i).im) : ℝ) : ℂ) := by
  have hsym : ∀ i j, C i j = C j i := fun i j => by
    have := congrFun (congrFun hC j) i
    simpa [Matrix.transpose_apply] using this
  have hterm : ∀ i j, star (w i) * ((cx C) i j * w j) =
      ((C i j * ((w i).re * (w j).re + (w i).im * (w j).im) : ℝ) : ℂ) +
        ((C i j * ((w i).re * (w j).im - (w i).im * (w j).re) : ℝ) : ℂ) * I := by
    intro i j
    apply Complex.ext <;>
      simp [cx, Complex.mul_re, Complex.mul_im, Complex.star_def] <;> ring
  have hL : ip w (cx C *ᵥ w) = ∑ i, ∑ j, star (w i) * ((cx C) i j * w j) := by
    unfold ip
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have him0 : ∑ i, ∑ j, C i j * ((w i).re * (w j).im - (w i).im * (w j).re) = 0 := by
    have hs : ∑ i, ∑ j, C i j * ((w i).im * (w j).re) = ∑ i, ∑ j, C i j * ((w i).re * (w j).im) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]
      ring
    have hd : ∑ i, ∑ j, C i j * ((w i).re * (w j).im - (w i).im * (w j).re) =
        ∑ i, ∑ j, C i j * ((w i).re * (w j).im) - ∑ i, ∑ j, C i j * ((w i).im * (w j).re) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hd, hs, sub_self]
  have hre : ∑ i, ∑ j, C i j * ((w i).re * (w j).re + (w i).im * (w j).im) =
      (fun i => (w i).re) ⬝ᵥ (C *ᵥ fun i => (w i).re) +
        (fun i => (w i).im) ⬝ᵥ (C *ᵥ fun i => (w i).im) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h1 : ∑ i, ∑ j, star (w i) * ((cx C) i j * w j) =
      ((∑ i, ∑ j, C i j * ((w i).re * (w j).re + (w i).im * (w j).im) : ℝ) : ℂ) +
        ((∑ i, ∑ j, C i j * ((w i).re * (w j).im - (w i).im * (w j).re) : ℝ) : ℂ) * I := by
    simp only [hterm, Complex.ofReal_sum, Finset.sum_add_distrib, Finset.sum_mul]
  rw [hL, h1, him0, hre]
  simp

theorem ip_cx_im (C : Matrix (Fin n) (Fin n) ℝ) (hC : Cᵀ = C) (w : Fin n → ℂ) :
    (ip w (cx C *ᵥ w)).im = 0 := by
  rw [ip_cx_mulVec C hC w, Complex.ofReal_im]

theorem ip_add_right (x y z : Fin n → ℂ) : ip x (y + z) = ip x y + ip x z := by
  simp [ip, mul_add, Finset.sum_add_distrib]

theorem ip_smul_right (a : ℂ) (x y : Fin n → ℂ) : ip x (a • y) = a * ip x y := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem ip_sub_left (x y z : Fin n → ℂ) : ip (x - y) z = ip x z - ip y z := by
  simp [ip, sub_mul, Finset.sum_sub_distrib]

theorem ip_smul_left (a : ℂ) (x y : Fin n → ℂ) : ip (a • x) y = star a * ip x y := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem ip_conj (x y : Fin n → ℂ) : ip y x = star (ip x y) := by
  simp only [ip, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

def gq (A B : Matrix (Fin n) (Fin n) ℝ) (N : ℝ) (u : Fin n → ℝ) : ℝ :=
  u ⬝ᵥ (B *ᵥ u) + N * ((A *ᵥ u) ⬝ᵥ (A *ᵥ u))

theorem continuous_gq (A B : Matrix (Fin n) (Fin n) ℝ) (N : ℝ) : Continuous (gq A B N) := by
  unfold gq
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

theorem gq_smul (A B : Matrix (Fin n) (Fin n) ℝ) (N a : ℝ) (u : Fin n → ℝ) :
    gq A B N (a • u) = a ^ 2 * gq A B N u := by
  unfold gq
  simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem gq_mono (A B : Matrix (Fin n) (Fin n) ℝ) {N N' : ℝ} (h : N ≤ N') (u : Fin n → ℝ) :
    gq A B N u ≤ gq A B N' u := by
  unfold gq
  have : 0 ≤ (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  nlinarith

theorem dot_self_nonneg (u : Fin n → ℝ) : 0 ≤ u ⬝ᵥ u := by
  simp only [dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem dot_self_pos {u : Fin n → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  rcases (dot_self_nonneg u).lt_or_eq with h | h
  · exact h
  · exact absurd (dotProduct_self_eq_zero.mp h.symm) hu

theorem exists_coercive (A B : Matrix (Fin n) (Fin n) ℝ)
    (hdef : ∀ u : Fin n → ℝ, A *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (B *ᵥ u)) :
    ∃ N c : ℝ, 0 ≤ N ∧ 0 < c ∧ ∀ u : Fin n → ℝ, c * (u ⬝ᵥ u) ≤ gq A B N u := by
  set S : Set (Fin n → ℝ) := {u | u ⬝ᵥ u = 1} with hSdef
  have hcont : Continuous fun u : Fin n → ℝ => u ⬝ᵥ u := by
    simp only [dotProduct]
    fun_prop
  have hSc : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hcont continuous_const) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    have h1 : u i * u i ≤ u ⬝ᵥ u := by
      simp only [dotProduct]
      exact Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    have hu1 : u ⬝ᵥ u = 1 := hu
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg (u i), sq_abs (u i)]
  have hcover : S ⊆ ⋃ k : ℕ, {u | 0 < gq A B k u} := by
    intro u hu
    have hu0 : u ≠ 0 := by
      intro h
      have : u ⬝ᵥ u = 1 := hu
      rw [h, dotProduct_zero] at this
      exact zero_ne_one this
    by_cases hA : A *ᵥ u = 0
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      show 0 < gq A B ((0 : ℕ) : ℝ) u
      simp only [gq, Nat.cast_zero, zero_mul, add_zero]
      exact hdef u hA hu0
    · have hpos : 0 < (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := dot_self_pos hA
      obtain ⟨k, hk⟩ := exists_nat_gt (|u ⬝ᵥ (B *ᵥ u)| / ((A *ᵥ u) ⬝ᵥ (A *ᵥ u)))
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      show 0 < gq A B (k : ℝ) u
      unfold gq
      have h1 : |u ⬝ᵥ (B *ᵥ u)| < k * ((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) := by
        rwa [div_lt_iff₀ hpos] at hk
      have h2 := neg_abs_le (u ⬝ᵥ (B *ᵥ u))
      linarith
  obtain ⟨t, ht⟩ := hSc.elim_finite_subcover (fun k : ℕ => {u | 0 < gq A B k u})
    (fun k => isOpen_lt continuous_const (continuous_gq A B k)) hcover
  set K : ℕ := t.sup id with hK
  have hSK : ∀ u ∈ S, 0 < gq A B K u := by
    intro u hu
    obtain ⟨k, hk, hku⟩ := Set.mem_iUnion₂.mp (ht hu)
    have hkK : (k : ℝ) ≤ K := by
      exact_mod_cast Finset.le_sup (f := id) hk
    exact lt_of_lt_of_le hku (gq_mono A B hkK u)
  by_cases hne : S.Nonempty
  · obtain ⟨u0, hu0S, hmin⟩ := hSc.exists_isMinOn hne (continuous_gq A B K).continuousOn
    refine ⟨K, gq A B K u0, Nat.cast_nonneg K, hSK u0 hu0S, fun u => ?_⟩
    by_cases hu : u = 0
    · subst hu
      simp [gq]
    · have hpos := dot_self_pos hu
      set s := Real.sqrt (u ⬝ᵥ u) with hs
      have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
      have hss : s ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hpos.le
      have hu'S : s⁻¹ • u ∈ S := by
        show (s⁻¹ • u) ⬝ᵥ (s⁻¹ • u) = 1
        rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
          hss, inv_mul_cancel₀ hpos.ne']
      have h1 : gq A B K u0 ≤ gq A B K (s⁻¹ • u) := hmin hu'S
      rw [gq_smul, inv_pow, hss] at h1
      have h2 : gq A B K u0 * (u ⬝ᵥ u) ≤ gq A B K u := by
        have := mul_le_mul_of_nonneg_right h1 hpos.le
        rwa [mul_comm (u ⬝ᵥ u)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at this
      linarith
  · refine ⟨0, 1, le_refl 0, one_pos, fun u => ?_⟩
    by_cases hu : u = 0
    · subst hu
      simp [gq]
    · exfalso
      apply hne
      have hpos := dot_self_pos hu
      set s := Real.sqrt (u ⬝ᵥ u) with hs
      have hss : s ^ 2 = u ⬝ᵥ u := Real.sq_sqrt hpos.le
      refine ⟨s⁻¹ • u, ?_⟩
      show (s⁻¹ • u) ⬝ᵥ (s⁻¹ • u) = 1
      rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow,
        hss, inv_mul_cancel₀ hpos.ne']

theorem coercive_cx (A B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ = B) {N c : ℝ}
    (hcoer : ∀ u : Fin n → ℝ, c * (u ⬝ᵥ u) ≤ gq A B N u) (w : Fin n → ℂ) :
    c * nsq w ≤ (ip w (cx B *ᵥ w)).re + N * nsq (cx A *ᵥ w) := by
  rw [ip_cx_mulVec B hB, Complex.ofReal_re, nsq_cx_mulVec, nsq_eq_dot]
  have h1 := hcoer fun i => (w i).re
  have h2 := hcoer fun i => (w i).im
  unfold gq at h1 h2
  nlinarith

theorem cx_sub (A B : Matrix (Fin n) (Fin n) ℝ) : cx (A - B) = cx A - cx B := by
  ext i j
  simp [cx]

theorem norm_cx (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : ‖cx A i j‖ = |A i j| := by
  simp [cx, Complex.norm_real]

theorem frob_cx_le (A A' : Matrix (Fin n) (Fin n) ℝ) {δ : ℝ} (hδ1 : δ ≤ 1)
    (h : ∀ i j, |A' i j - A i j| ≤ δ) :
    (∑ i, ∑ j, ‖cx A' i j‖ ^ 2) ≤ ∑ i, ∑ j, (|A i j| + 1) ^ 2 := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [norm_cx]
  have h2 : |A' i j| ≤ |A i j| + 1 := by
    have := abs_sub_abs_le_abs_sub (A' i j) (A i j)
    linarith [h i j]
  have h3 : 0 ≤ |A' i j| := abs_nonneg _
  nlinarith

theorem frob_cx_sub_le (A A' : Matrix (Fin n) (Fin n) ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i j, |A' i j - A i j| ≤ δ) :
    (∑ i, ∑ j, ‖cx (A' - A) i j‖ ^ 2) ≤ (n : ℝ) ^ 2 * δ ^ 2 :=
  frob_le_of_entry _ hδ fun i j => by
    rw [norm_cx]
    simpa using h i j

theorem norm_ip_small (w v : Fin n → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hv : nsq v ≤ (n : ℝ) ^ 2 * δ ^ 2 * nsq w) : ‖ip w v‖ ≤ ((n : ℝ) + 1) * δ * nsq w := by
  have ht : 0 < ((n : ℝ) + 1) * δ := by positivity
  have h := norm_ip_le w v ht
  have hw := nsq_nonneg w
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : nsq v / (((n : ℝ) + 1) * δ) ≤ ((n : ℝ) + 1) * δ * nsq w := by
    rw [div_le_iff₀ ht]
    have : (n : ℝ) ^ 2 * δ ^ 2 * nsq w ≤ ((n : ℝ) + 1) * δ * nsq w * (((n : ℝ) + 1) * δ) := by
      have hsq : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg δ) hw)]
    linarith
  linarith

theorem pos2_real {c₁ N nn δ Nw RB RB0 NAw Nz Nd : ℝ} (hN : 0 ≤ N) (hNw : 0 ≤ Nw)
    (h1 : c₁ * Nw ≤ RB0 + N * NAw) (h2 : RB0 ≤ RB + (nn + 1) * δ * Nw)
    (h3 : NAw ≤ 2 * Nz + 2 * Nd) (h4 : Nd ≤ nn ^ 2 * δ ^ 2 * Nw)
    (hs1 : (nn + 1) * δ ≤ c₁ / 4) (hs2 : 2 * N * (nn ^ 2 * δ ^ 2) ≤ c₁ / 4) :
    (c₁ / 2) * Nw ≤ RB + 2 * N * Nz := by
  have t1 : N * NAw ≤ N * (2 * Nz + 2 * Nd) := mul_le_mul_of_nonneg_left h3 hN
  have t2 : N * Nd ≤ N * (nn ^ 2 * δ ^ 2 * Nw) := mul_le_mul_of_nonneg_left h4 hN
  have t3 : (nn + 1) * δ * Nw ≤ c₁ / 4 * Nw := mul_le_mul_of_nonneg_right hs1 hNw
  have t4 : 2 * N * (nn ^ 2 * δ ^ 2) * Nw ≤ c₁ / 4 * Nw := mul_le_mul_of_nonneg_right hs2 hNw
  have e1 : N * (2 * Nz + 2 * Nd) = 2 * N * Nz + 2 * (N * Nd) := by ring
  have e2 : 2 * (N * (nn ^ 2 * δ ^ 2 * Nw)) = 2 * N * (nn ^ 2 * δ ^ 2) * Nw := by ring
  linarith

theorem lower_real {η c₁ N nn a b δ ε Nw Nz RB e1 e2 e3 : ℝ}
    (hη : 0 < η) (hηδ : η ≤ δ) (hδ : 0 < δ) (hN : 0 ≤ N) (hNw : 0 ≤ Nw) (hε : 0 ≤ ε)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hnn : 0 ≤ nn)
    (hpos : (c₁ / 2) * Nw ≤ RB + 2 * N * Nz)
    (h1 : |e1| ≤ (nn + 1) * (δ * η) * Nw) (h2 : |e2| ≤ (a + b) / 2 * Nw)
    (h3 : |e3| ≤ (nn + 1) * (a + 1) * (δ * η) * Nw)
    (hs1 : (nn + 1) * δ ≤ c₁ / 12) (hs2 : N * δ * (a + b) ≤ c₁ / 12)
    (hs3 : 2 * N * (nn + 1) * (a + 1) * δ ^ 2 ≤ c₁ / 12) :
    η * (c₁ / 4) * Nw ≤
      η * RB + (2 * N * η) * Nz + ε * Nw + e1 - (2 * N * η) * η * e2 + (2 * N * η) * e3 := by
  have t1 : η * ((c₁ / 2) * Nw) ≤ η * (RB + 2 * N * Nz) := mul_le_mul_of_nonneg_left hpos hη.le
  have t2 : -((nn + 1) * (δ * η) * Nw) ≤ e1 := by
    have := neg_abs_le e1
    linarith
  have hk0 : 0 ≤ 2 * N * η * η := by positivity
  have t3 : (2 * N * η) * η * e2 ≤ (2 * N * η) * η * ((a + b) / 2 * Nw) :=
    mul_le_mul_of_nonneg_left (le_trans (le_abs_self e2) h2) hk0
  have t4 : (2 * N * η) * η * ((a + b) / 2 * Nw) ≤ η * (N * δ * (a + b)) * Nw := by
    have hk : 0 ≤ N * (a + b) * Nw := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηδ hη.le) hk
    calc (2 * N * η) * η * ((a + b) / 2 * Nw) = N * (a + b) * Nw * (η * η) := by ring
      _ ≤ N * (a + b) * Nw * (η * δ) := this
      _ = η * (N * δ * (a + b)) * Nw := by ring
  have hk1 : 0 ≤ 2 * N * η := by positivity
  have t5 : (2 * N * η) * (-((nn + 1) * (a + 1) * (δ * η) * Nw)) ≤ (2 * N * η) * e3 := by
    have : -((nn + 1) * (a + 1) * (δ * η) * Nw) ≤ e3 := by
      have := neg_abs_le e3
      linarith
    exact mul_le_mul_of_nonneg_left this hk1
  have t6 : (2 * N * η) * ((nn + 1) * (a + 1) * (δ * η) * Nw) ≤
      η * (2 * N * (nn + 1) * (a + 1) * δ ^ 2) * Nw := by
    have hk : 0 ≤ 2 * N * (nn + 1) * (a + 1) * δ * Nw := by positivity
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hηδ hη.le) hk
    calc (2 * N * η) * ((nn + 1) * (a + 1) * (δ * η) * Nw) =
          2 * N * (nn + 1) * (a + 1) * δ * Nw * (η * η) := by ring
      _ ≤ 2 * N * (nn + 1) * (a + 1) * δ * Nw * (η * δ) := this
      _ = η * (2 * N * (nn + 1) * (a + 1) * δ ^ 2) * Nw := by ring
  have hηNw : 0 ≤ η * Nw := mul_nonneg hη.le hNw
  have s1 : η * Nw * ((nn + 1) * δ) ≤ η * Nw * (c₁ / 12) := mul_le_mul_of_nonneg_left hs1 hηNw
  have s2 : η * Nw * (N * δ * (a + b)) ≤ η * Nw * (c₁ / 12) := mul_le_mul_of_nonneg_left hs2 hηNw
  have s3 : η * Nw * (2 * N * (nn + 1) * (a + 1) * δ ^ 2) ≤ η * Nw * (c₁ / 12) :=
    mul_le_mul_of_nonneg_left hs3 hηNw
  have s4 : 0 ≤ ε * Nw := mul_nonneg hε hNw
  have r1 : (nn + 1) * (δ * η) * Nw = η * Nw * ((nn + 1) * δ) := by ring
  have r2 : η * (N * δ * (a + b)) * Nw = η * Nw * (N * δ * (a + b)) := by ring
  have r3 : η * (2 * N * (nn + 1) * (a + 1) * δ ^ 2) * Nw =
      η * Nw * (2 * N * (nn + 1) * (a + 1) * δ ^ 2) := by ring
  have r4 : (2 * N * η) * (-((nn + 1) * (a + 1) * (δ * η) * Nw)) =
      -((2 * N * η) * ((nn + 1) * (a + 1) * (δ * η) * Nw)) := by ring
  have r5 : η * (c₁ / 4) * Nw = η * ((c₁ / 2) * Nw) - 3 * (η * Nw * (c₁ / 12)) := by ring
  rw [r4] at t5
  linarith

theorem final_real {η c₁ Nw Ny NS im : ℝ} (hη : 0 < η) (hc₁ : 0 < c₁) (hNw : 0 ≤ Nw)
    (hlow : η * (c₁ / 4) * Nw ≤ im) (hS : NS ≤ 3 * Nw)
    (hup : im ≤ (η * c₁ / 12 * NS + Ny / (η * c₁ / 12)) / 2) :
    c₁ ^ 2 / 48 * η ^ 2 * Nw ≤ Ny := by
  have ht : 0 < η * c₁ / 12 := by positivity
  have h1 : η * c₁ / 12 * NS ≤ η * c₁ / 12 * (3 * Nw) := mul_le_mul_of_nonneg_left hS ht.le
  have key : η * c₁ * Nw / 4 ≤ Ny / (η * c₁ / 12) := by
    have e : η * c₁ / 12 * (3 * Nw) = η * c₁ * Nw / 4 := by ring
    linarith
  have h2 := mul_le_mul_of_nonneg_left key ht.le
  rw [mul_div_cancel₀ _ ht.ne'] at h2
  calc c₁ ^ 2 / 48 * η ^ 2 * Nw = η * c₁ / 12 * (η * c₁ * Nw / 4) := by ring
    _ ≤ Ny := h2

set_option maxHeartbeats 1000000 in

theorem key_bound (A B : Matrix (Fin n) (Fin n) ℝ) (hB : Bᵀ = B)
    (hdef : ∀ u : Fin n → ℝ, A *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ (B *ᵥ u)) :
    ∃ δ > 0, ∃ c > 0, ∀ A' B' : Matrix (Fin n) (Fin n) ℝ, A'ᵀ = A' → B'ᵀ = B' →
      (∀ i j, |A' i j - A i j| ≤ δ) → (∀ i j, |B' i j - B i j| ≤ δ) →
      ∀ (E : Matrix (Fin n) (Fin n) ℂ) (η ε : ℝ), 0 < η → η ≤ δ → 0 ≤ ε →
      (∀ i j, ‖E i j‖ ≤ δ * η) → ∀ w : Fin n → ℂ,
      c * η ^ 2 * nsq w ≤
        nsq ((cx A' + (I * (η : ℂ)) • cx B' + E + (I * (ε : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ))
          *ᵥ w) := by
  obtain ⟨N, c₁, hN, hc₁, hcoer⟩ := exists_coercive A B hdef
  obtain ⟨a, ha, ha0⟩ : ∃ a : ℝ, a = ∑ i, ∑ j, (|A i j| + 1) ^ 2 ∧ 0 ≤ a :=
    ⟨_, rfl, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _⟩
  obtain ⟨b, hb, hb0⟩ : ∃ b : ℝ, b = ∑ i, ∑ j, (|B i j| + 1) ^ 2 ∧ 0 ≤ b :=
    ⟨_, rfl, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _⟩
  obtain ⟨nn, hnn, hnn0⟩ : ∃ nn : ℝ, nn = (n : ℝ) ∧ 0 ≤ nn := ⟨_, rfl, Nat.cast_nonneg n⟩
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 12 * (nn + 1) + 12 * N * (a + b) +
      24 * N * (nn + 1) * (a + 1) + 8 * N * nn ^ 2 + 1 := ⟨_, rfl⟩
  obtain ⟨K', hK'def⟩ : ∃ K' : ℝ, K' = 8 * (N + 1) ^ 2 * (a + 1) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; positivity
  have hK' : 0 < K' := by rw [hK'def]; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (min 1 (c₁ / K)) (1 / K') := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδdef]; exact lt_min (lt_min one_pos (div_pos hc₁ hK)) (div_pos one_pos hK')
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hδc : δ ≤ c₁ / K := by rw [hδdef]; exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hδK' : δ ≤ 1 / K' := by rw [hδdef]; exact min_le_right _ _
  have hδK : δ * K ≤ c₁ := by rwa [le_div_iff₀ hK] at hδc
  have hδK'' : δ * K' ≤ 1 := by rwa [le_div_iff₀ hK'] at hδK'
  have hδ2 : δ ^ 2 ≤ δ := by
    calc δ ^ 2 = δ * δ := sq δ
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hδ1 hδ0.le
      _ = δ := mul_one δ

  have hp1 : 0 ≤ 12 * N * (a + b) := by positivity
  have hp2 : 0 ≤ 24 * N * (nn + 1) * (a + 1) := by positivity
  have hp3 : 0 ≤ 8 * N * nn ^ 2 := by positivity
  have hp4 : 0 ≤ 12 * (nn + 1) := by positivity
  have hs1 : (nn + 1) * δ ≤ c₁ / 12 := by
    have h : 12 * (nn + 1) * δ ≤ K * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
    linarith
  have hs1' : (nn + 1) * δ ≤ c₁ / 4 := by linarith
  have hs2 : N * δ * (a + b) ≤ c₁ / 12 := by
    have h : 12 * N * (a + b) * δ ≤ K * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
    linarith
  have hs3 : 2 * N * (nn + 1) * (a + 1) * δ ^ 2 ≤ c₁ / 12 := by
    have h0 : 0 ≤ 24 * N * (nn + 1) * (a + 1) := hp2
    have h : 24 * N * (nn + 1) * (a + 1) * δ ^ 2 ≤ 24 * N * (nn + 1) * (a + 1) * δ :=
      mul_le_mul_of_nonneg_left hδ2 h0
    have h' : 24 * N * (nn + 1) * (a + 1) * δ ≤ K * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ0.le
    linarith
  have hs4 : 2 * N * (nn ^ 2 * δ ^ 2) ≤ c₁ / 4 := by
    have h : 8 * N * nn ^ 2 * δ ^ 2 ≤ 8 * N * nn ^ 2 * δ := mul_le_mul_of_nonneg_left hδ2 hp3
    have h' : 8 * N * nn ^ 2 * δ ≤ K * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
    have e : 2 * N * (nn ^ 2 * δ ^ 2) = (8 * N * nn ^ 2 * δ ^ 2) / 4 := by ring
    linarith
  have hs5 : 8 * N ^ 2 * a * δ ^ 2 ≤ 1 := by
    have h7 : 8 * N ^ 2 * a ≤ K' := by
      rw [hK'def]
      have hNN : N ^ 2 ≤ (N + 1) ^ 2 := pow_le_pow_left₀ hN (by linarith) 2
      have hm := mul_le_mul hNN (by linarith : a ≤ a + 1) ha0 (by positivity)
      linarith
    have h8 : 8 * N ^ 2 * a * δ ^ 2 ≤ 8 * N ^ 2 * a * δ :=
      mul_le_mul_of_nonneg_left hδ2 (by positivity)
    have h9 : 8 * N ^ 2 * a * δ ≤ K' * δ := mul_le_mul_of_nonneg_right h7 hδ0.le
    linarith
  refine ⟨δ, hδ0, c₁ ^ 2 / 48, by positivity, ?_⟩
  intro A' B' hA' hB' hAd hBd E η ε hη hηδ hε hE w
  have hw0 := nsq_nonneg w
  obtain ⟨z, hzdef⟩ : ∃ z : Fin n → ℂ, z = cx A' *ᵥ w := ⟨_, rfl⟩
  have hy : (cx A' + (I * (η : ℂ)) • cx B' + E + (I * (ε : ℂ)) •
      (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ w =
        z + (I * (η : ℂ)) • (cx B' *ᵥ w) + E *ᵥ w + (I * (ε : ℂ)) • w := by
    rw [hzdef]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hy]
  obtain ⟨y, hydef⟩ : ∃ y : Fin n → ℂ,
      y = z + (I * (η : ℂ)) • (cx B' *ᵥ w) + E *ᵥ w + (I * (ε : ℂ)) • w := ⟨_, rfl⟩
  rw [← hydef]

  have hz : nsq z ≤ a * nsq w := by
    rw [hzdef, ha]
    exact (nsq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (frob_cx_le A A' hδ1 hAd) hw0)
  have hBw : nsq (cx B' *ᵥ w) ≤ b * nsq w := by
    rw [hb]
    exact (nsq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (frob_cx_le B B' hδ1 hBd) hw0)
  have hEw : nsq (E *ᵥ w) ≤ nn ^ 2 * (δ * η) ^ 2 * nsq w := by
    rw [hnn]
    exact (nsq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
      (frob_le_of_entry E (by positivity) hE) hw0)
  have hAdw : nsq (cx (A - A') *ᵥ w) ≤ nn ^ 2 * δ ^ 2 * nsq w := by
    rw [hnn]
    refine (nsq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right ?_ hw0)
    have hAd' : ∀ i j, |A i j - A' i j| ≤ δ := fun i j => by rw [abs_sub_comm]; exact hAd i j
    exact frob_cx_sub_le A' A hδ0.le hAd'
  have hBdw : nsq (cx (B' - B) *ᵥ w) ≤ nn ^ 2 * δ ^ 2 * nsq w := by
    rw [hnn]
    exact (nsq_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right
      (frob_cx_sub_le B B' hδ0.le hBd) hw0)

  have hpos2 : (c₁ / 2) * nsq w ≤ (ip w (cx B' *ᵥ w)).re + 2 * N * nsq z := by
    have h1 := coercive_cx A B hB hcoer w
    have h2 : (ip w (cx B *ᵥ w)).re ≤ (ip w (cx B' *ᵥ w)).re + (nn + 1) * δ * nsq w := by
      have hsplit : ip w (cx B *ᵥ w) = ip w (cx B' *ᵥ w) - ip w (cx (B' - B) *ᵥ w) := by
        rw [cx_sub, Matrix.sub_mulVec]
        simp only [ip, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        ring
      have hb' := norm_ip_small w (cx (B' - B) *ᵥ w) hδ0 (by rw [← hnn]; exact hBdw)
      have hre := Complex.abs_re_le_norm (ip w (cx (B' - B) *ᵥ w))
      rw [hsplit, Complex.sub_re]
      have := neg_abs_le (ip w (cx (B' - B) *ᵥ w)).re
      rw [← hnn] at hb'
      linarith
    have h3 : nsq (cx A *ᵥ w) ≤ 2 * nsq z + 2 * nsq (cx (A - A') *ᵥ w) := by
      have hsum : cx A *ᵥ w = z + cx (A - A') *ᵥ w := by
        rw [hzdef, cx_sub, Matrix.sub_mulVec]
        abel
      rw [hsum]
      exact nsq_add_le _ _
    exact pos2_real hN hw0 h1 h2 h3 hAdw hs1' hs4

  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 2 * N * η := ⟨_, rfl⟩
  have hreal_A : (ip w z).im = 0 := by rw [hzdef]; exact ip_cx_im A' hA' w
  have hreal_B : (ip w (cx B' *ᵥ w)).im = 0 := ip_cx_im B' hB' w
  have hzz : ip z z = (nsq z : ℂ) := ip_self z
  have hww : ip w w = (nsq w : ℂ) := ip_self w
  have hzw : (ip z w).im = 0 := by
    rw [ip_conj w z]
    simp [Complex.star_def, Complex.conj_im, hreal_A]
  have hexpand : ip (w - (I * (κ : ℂ)) • z) y = ip w y + (I * (κ : ℂ)) * ip z y := by
    rw [ip_sub_left, ip_smul_left]
    simp only [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have him : (ip (w - (I * (κ : ℂ)) • z) y).im = η * (ip w (cx B' *ᵥ w)).re + κ * nsq z +
      ε * nsq w + (ip w (E *ᵥ w)).im - κ * η * (ip z (cx B' *ᵥ w)).im +
        κ * (ip z (E *ᵥ w)).re := by
    rw [hexpand, hydef]
    simp only [ip_add_right, ip_smul_right, hzz, hww]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, hreal_A, hreal_B, hzw]
    ring

  have hE1 : ‖ip w (E *ᵥ w)‖ ≤ (nn + 1) * (δ * η) * nsq w := by
    have := norm_ip_small w (E *ᵥ w) (mul_pos hδ0 hη) (by rw [← hnn]; exact hEw)
    rwa [← hnn] at this
  have hzB : ‖ip z (cx B' *ᵥ w)‖ ≤ (a + b) / 2 * nsq w := by
    have h := norm_ip_le z (cx B' *ᵥ w) one_pos
    have e : (1 * nsq z + nsq (cx B' *ᵥ w) / 1) / 2 ≤ (a * nsq w + b * nsq w) / 2 := by
      rw [one_mul, div_one]
      linarith
    have e2 : (a * nsq w + b * nsq w) / 2 = (a + b) / 2 * nsq w := by ring
    linarith
  have hzE : ‖ip z (E *ᵥ w)‖ ≤ (nn + 1) * (a + 1) * (δ * η) * nsq w := by
    have ht : 0 < (nn + 1) * (δ * η) := by positivity
    have h := norm_ip_le z (E *ᵥ w) ht
    have h1 : nsq (E *ᵥ w) / ((nn + 1) * (δ * η)) ≤ (nn + 1) * (δ * η) * nsq w := by
      rw [div_le_iff₀ ht]
      have hsq : nn ^ 2 ≤ (nn + 1) ^ 2 := pow_le_pow_left₀ hnn0 (by linarith) 2
      have := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg (δ * η)) hw0)
      have e : (nn + 1) * (δ * η) * nsq w * ((nn + 1) * (δ * η)) =
          (nn + 1) ^ 2 * ((δ * η) ^ 2 * nsq w) := by ring
      have e' : nn ^ 2 * (δ * η) ^ 2 * nsq w = nn ^ 2 * ((δ * η) ^ 2 * nsq w) := by ring
      linarith
    have h2 : (nn + 1) * (δ * η) * nsq z ≤ (nn + 1) * (δ * η) * (a * nsq w) :=
      mul_le_mul_of_nonneg_left hz ht.le
    have e : ((nn + 1) * (δ * η) * (a * nsq w) + (nn + 1) * (δ * η) * nsq w) / 2 ≤
        (nn + 1) * (a + 1) * (δ * η) * nsq w := by
      have h0 : 0 ≤ (nn + 1) * (a + 1) * (δ * η) * nsq w := by positivity
      have e0 : ((nn + 1) * (δ * η) * (a * nsq w) + (nn + 1) * (δ * η) * nsq w) / 2 =
          ((nn + 1) * (a + 1) * (δ * η) * nsq w) / 2 := by ring
      linarith
    linarith
  have hlow : η * (c₁ / 4) * nsq w ≤ (ip (w - (I * (κ : ℂ)) • z) y).im := by
    rw [him, hκ]
    exact lower_real hη hηδ hδ0 hN hw0 hε ha0 hb0 hnn0 hpos2
      ((Complex.abs_im_le_norm _).trans hE1) ((Complex.abs_im_le_norm _).trans hzB)
      ((Complex.abs_re_le_norm _).trans hzE) hs1 hs2 hs3

  have hSw3 : nsq (w - (I * (κ : ℂ)) • z) ≤ 3 * nsq w := by
    have h1 := nsq_add_le w (-((I * (κ : ℂ)) • z))
    have h2 : nsq (-((I * (κ : ℂ)) • z)) = κ ^ 2 * nsq z := by
      rw [show -((I * (κ : ℂ)) • z) = (-(I * (κ : ℂ))) • z by rw [neg_smul], nsq_smul]
      simp [norm_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [h2, ← sub_eq_add_neg] at h1
    have h3 : κ ^ 2 * nsq z ≤ κ ^ 2 * (a * nsq w) := mul_le_mul_of_nonneg_left hz (sq_nonneg κ)
    have h4 : 2 * (κ ^ 2 * a) ≤ 1 := by
      rw [hκ]
      have h5 : 8 * N ^ 2 * a * η ^ 2 ≤ 8 * N ^ 2 * a * δ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le hηδ 2) (by positivity)
      have e : 2 * ((2 * N * η) ^ 2 * a) = 8 * N ^ 2 * a * η ^ 2 := by ring
      linarith
    have h6 : 2 * (κ ^ 2 * (a * nsq w)) ≤ nsq w := by
      have := mul_le_mul_of_nonneg_right h4 hw0
      have e : 2 * (κ ^ 2 * (a * nsq w)) = 2 * (κ ^ 2 * a) * nsq w := by ring
      linarith
    linarith
  have hup : (ip (w - (I * (κ : ℂ)) • z) y).im ≤
      (η * c₁ / 12 * nsq (w - (I * (κ : ℂ)) • z) + nsq y / (η * c₁ / 12)) / 2 := by
    have h1 := Complex.im_le_norm (ip (w - (I * (κ : ℂ)) • z) y)
    have h2 := norm_ip_le (w - (I * (κ : ℂ)) • z) y (t := η * c₁ / 12) (by positivity)
    linarith
  exact final_real hη hc₁ hw0 hlow hSw3 hup

theorem key_inj {T : Matrix (Fin n) (Fin n) ℂ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hT : ∀ w, c * η ^ 2 * nsq w ≤ nsq (T *ᵥ w)) : ∀ w, T *ᵥ w = 0 → w = 0 := by
  intro w hw
  have h := hT w
  rw [hw] at h
  have h0 : nsq (0 : Fin n → ℂ) = 0 := by simp [nsq]
  rw [h0] at h
  have hpos : 0 < c * η ^ 2 := by positivity
  have hw0 : nsq w ≤ 0 := by nlinarith [nsq_nonneg w]
  exact (nsq_zero_iff w).mp (le_antisymm hw0 (nsq_nonneg w))

theorem inv_col_bound {T : Matrix (Fin n) (Fin n) ℂ} {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hT : ∀ w, c * η ^ 2 * nsq w ≤ nsq (T *ᵥ w)) (j : Fin n) :
    T.det ≠ 0 ∧ nsq (fun i => T⁻¹ i j) ≤ 1 / (c * η ^ 2) := by
  have hinj := key_inj hc hη hT
  have hdet : T.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hv (hinj v hTv)
  refine ⟨hdet, ?_⟩
  have hcol : T *ᵥ (fun i => T⁻¹ i j) = Pi.single j 1 := by
    have : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hdet)
    funext i
    have h := congrFun (congrFun this i) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h]
  have h := hT (fun i => T⁻¹ i j)
  rw [hcol] at h
  have h1 : nsq (Pi.single j (1 : ℂ) : Fin n → ℂ) = 1 := by
    unfold nsq
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  rw [h1] at h
  have hpos : 0 < c * η ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  linarith

theorem entry_le_of_nsq {v : Fin n → ℂ} {r : ℝ} (h : nsq v ≤ r) (i : Fin n) : ‖v i‖ ^ 2 ≤ r := by
  refine le_trans ?_ h
  unfold nsq
  exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

end
end RecognitionPhysics.Gravity.SevenGaps.Title1DGravHypLinear
