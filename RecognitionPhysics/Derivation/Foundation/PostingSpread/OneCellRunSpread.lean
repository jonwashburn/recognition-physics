import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.OneCellRunStart

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

open ComplexConjugate

variable {n : ℕ}

noncomputable def endQ (κ ħ : ℝ) : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ) :=
  ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) • (endRead 0 - endRead (Fin.last n))

theorem ip_endQ (κ ħ : ℝ) (u w : Fin (n + 1) → ℂ) :
    ip u (endQ κ ħ w) = ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) *
      (conj (u 0) * w 0 - conj (u (Fin.last n)) * w (Fin.last n)) := by
  rw [endQ, LinearMap.smul_apply, LinearMap.sub_apply, ip_smul_right, ip_sub_right, endRead_apply, endRead_apply,
    ip_endRead_right, ip_endRead_right]

theorem norm_ip_endQ_le (κ ħ : ℝ) (u w : Fin (n + 1) → ℂ) :
    ‖ip u (endQ κ ħ w)‖ ≤ 2 * κ ^ 2 / ħ ^ 2 * (‖u 0‖ * ‖w 0‖ + ‖u (Fin.last n)‖ * ‖w (Fin.last n)‖) := by
  rw [ip_endQ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc _ ≤ ‖conj (u 0) * w 0‖ + ‖conj (u (Fin.last n)) * w (Fin.last n)‖ := norm_sub_le _ _
    _ = _ := by simp [norm_mul]

theorem speedSqL_apply (κ ħ : ℝ) (ψ : Fin (n + 1) → ℂ) : speedSqL κ ħ ψ = speedL κ ħ (speedL κ ħ ψ) := rfl

theorem crossL_apply (κ ħ : ℝ) (ψ : Fin (n + 1) → ℂ) :
    crossL κ ħ ψ = placeL (speedL κ ħ ψ) + speedL κ ħ (placeL ψ) := rfl

theorem window_hop_speedSq (κ ħ : ℝ) (hħ : ħ ≠ 0) :
    (Complex.I / (ħ : ℂ)) • (hopL (n := n) κ * (speedL κ ħ * speedL κ ħ) - speedL κ ħ * speedL κ ħ * hopL κ) =
      endQ κ ħ * speedL κ ħ + speedL κ ħ * endQ κ ħ := by
  have alg : (Complex.I / (ħ : ℂ)) • (hopL (n := n) κ * (speedL κ ħ * speedL κ ħ) - speedL κ ħ * speedL κ ħ * hopL κ) =
      (Complex.I / (ħ : ℂ)) • (hopL (n := n) κ * speedL κ ħ - speedL κ ħ * hopL κ) * speedL κ ħ +
        speedL κ ħ * ((Complex.I / (ħ : ℂ)) • (hopL (n := n) κ * speedL κ ħ - speedL κ ħ * hopL κ)) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]
    congr 1
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  rw [alg, window_hop_speed κ ħ hħ]
  rfl

theorem speedSq_mean_moves {κ ħ : ℝ} (hħ : ħ ≠ 0) (ψ : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (hψ : HasDerivAt ψ (-(Complex.I / ħ) • hopL κ (ψ t)) t) :
    HasDerivAt (fun s => ip (ψ s) (speedSqL κ ħ (ψ s)))
      (ip (ψ t) (endQ κ ħ (speedL κ ħ (ψ t))) + ip (speedL κ ħ (ψ t)) (endQ κ ħ (ψ t))) t := by
  have h := mean_run_apply (κ := κ) (speedSqL κ ħ) ψ t hψ
  rw [hopChangeL, speedSqL, window_hop_speedSq κ ħ hħ] at h
  convert h using 1
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, ip_add_right, speedL_symm]

theorem norm_shift_le {ψ : Fin (n + 1) → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, ‖ψ j‖ ≤ B) (i : Fin (n + 1)) :
    ‖shift ψ i‖ ≤ B := by
  rw [shift_apply_val]
  split_ifs
  · simpa using hB
  · exact h _

theorem norm_shiftBack_le {ψ : Fin (n + 1) → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, ‖ψ j‖ ≤ B) (i : Fin (n + 1)) :
    ‖shiftBack ψ i‖ ≤ B := by
  rw [shiftBack_apply_val]
  split_ifs
  · exact h _
  · simpa using hB

theorem norm_speed_le {κ ħ : ℝ} {ψ : Fin (n + 1) → ℂ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, ‖ψ j‖ ≤ B)
    (i : Fin (n + 1)) : ‖speedL κ ħ ψ i‖ ≤ 2 * |κ / ħ| * B := by
  rw [speedL_apply, norm_mul]
  have e : ‖Complex.I * (κ : ℂ) / (ħ : ℂ)‖ = |κ / ħ| := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_div]
  rw [e]
  have hs := norm_sub_le (shift ψ i) (shiftBack ψ i)
  have h1 := norm_shift_le hB h i
  have h2 := norm_shiftBack_le hB h i
  have ha := abs_nonneg (κ / ħ)
  nlinarith

theorem speedSq_rate_le {κ ħ η : ℝ} (ψ : Fin (n + 1) → ℂ) (h1 : ∀ j, ‖ψ j‖ ≤ 1) (h0 : ‖ψ 0‖ ≤ η)
    (hn : ‖ψ (Fin.last n)‖ ≤ η) :
    ‖ip ψ (endQ κ ħ (speedL κ ħ ψ)) + ip (speedL κ ħ ψ) (endQ κ ħ ψ)‖ ≤ 8 * (2 * κ ^ 2 / ħ ^ 2) * |κ / ħ| * η := by
  have a := norm_ip_endQ_le κ ħ ψ (speedL κ ħ ψ)
  have b := norm_ip_endQ_le κ ħ (speedL κ ħ ψ) ψ
  have v0 := norm_speed_le (κ := κ) (ħ := ħ) zero_le_one h1 0
  have vn := norm_speed_le (κ := κ) (ħ := ħ) zero_le_one h1 (Fin.last n)
  have hk : 0 ≤ 2 * κ ^ 2 / ħ ^ 2 := by positivity
  have p0 := norm_nonneg (ψ 0)
  have pn := norm_nonneg (ψ (Fin.last n))
  have q0 := norm_nonneg (speedL κ ħ ψ 0)
  have qn := norm_nonneg (speedL κ ħ ψ (Fin.last n))
  have m0 : ‖ψ 0‖ * ‖speedL κ ħ ψ 0‖ ≤ η * (2 * |κ / ħ| * 1) := mul_le_mul h0 v0 q0 (p0.trans h0)
  have mn : ‖ψ (Fin.last n)‖ * ‖speedL κ ħ ψ (Fin.last n)‖ ≤ η * (2 * |κ / ħ| * 1) :=
    mul_le_mul hn vn qn (pn.trans hn)
  have hA : ‖ψ 0‖ * ‖speedL κ ħ ψ 0‖ + ‖ψ (Fin.last n)‖ * ‖speedL κ ħ ψ (Fin.last n)‖ ≤ 4 * |κ / ħ| * η := by
    linarith
  have hB : ‖speedL κ ħ ψ 0‖ * ‖ψ 0‖ + ‖speedL κ ħ ψ (Fin.last n)‖ * ‖ψ (Fin.last n)‖ ≤ 4 * |κ / ħ| * η := by
    rw [mul_comm ‖speedL κ ħ ψ 0‖, mul_comm ‖speedL κ ħ ψ (Fin.last n)‖]; exact hA
  calc _ ≤ ‖ip ψ (endQ κ ħ (speedL κ ħ ψ))‖ + ‖ip (speedL κ ħ ψ) (endQ κ ħ ψ)‖ := norm_add_le _ _
    _ ≤ 2 * κ ^ 2 / ħ ^ 2 * (4 * |κ / ħ| * η) + 2 * κ ^ 2 / ħ ^ 2 * (4 * |κ / ħ| * η) :=
        add_le_add (a.trans (mul_le_mul_of_nonneg_left hA hk)) (b.trans (mul_le_mul_of_nonneg_left hB hk))
    _ = _ := by ring

theorem speedSq_run_start (κ ħ : ℝ) (c : Fin (n + 1)) (hc0 : 0 < (c : ℕ)) (hcn : (c : ℕ) < n) :
    ip (hopRun κ ħ c 0) (speedSqL κ ħ (hopRun κ ħ c 0)) = ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) := by
  rw [hopRun_zero_eq, speedSqL_apply, speedSq_start κ ħ c hc0 hcn]

theorem cross_run_start (κ ħ : ℝ) (c : Fin (n + 1)) : ip (hopRun κ ħ c 0) (crossL κ ħ (hopRun κ ħ c 0)) = 0 := by
  rw [hopRun_zero_eq, cross_start]

theorem placeSq_run_start (κ ħ : ℝ) (c : Fin (n + 1)) :
    ip (hopRun κ ħ c 0) (placeL (placeL (hopRun κ ħ c 0))) = ((place c ^ 2 : ℝ) : ℂ) := by
  rw [hopRun_zero_eq, placeSq_start]

theorem speedSq_near {κ ħ η t : ℝ} (hħ : ħ ≠ 0) (ht : 0 ≤ t) (c : Fin (n + 1)) (hc0 : 0 < (c : ℕ))
    (hcn : (c : ℕ) < n)
    (hend : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖hopRun κ ħ c s 0‖ ≤ η ∧ ‖hopRun κ ħ c s (Fin.last n)‖ ≤ η) :
    ‖ip (hopRun κ ħ c t) (speedSqL κ ħ (hopRun κ ħ c t)) - ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ)‖ ≤
      8 * (2 * κ ^ 2 / ħ ^ 2) * |κ / ħ| * η * t := by
  have h := change_le (C := 8 * (2 * κ ^ 2 / ħ ^ 2) * |κ / ħ| * η) ht
    (fun s => speedSq_mean_moves hħ (hopRun κ ħ c) s (hopRun_moves κ ħ hħ c s)) (fun s hs => ?_)
  · rwa [speedSq_run_start κ ħ c hc0 hcn] at h
  · exact speedSq_rate_le _ (hopRun_entry_le_one κ ħ hħ c s) (hend s hs).1 (hend s hs).2

theorem cross_near {κ ħ η t : ℝ} (hħ : ħ ≠ 0) (ht : 0 ≤ t) (hη : 0 ≤ η) (c : Fin (n + 1)) (hc0 : 0 < (c : ℕ))
    (hcn : (c : ℕ) < n)
    (hend : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖hopRun κ ħ c s 0‖ ≤ η ∧ ‖hopRun κ ħ c s (Fin.last n)‖ ≤ η) :
    ‖ip (hopRun κ ħ c t) (crossL κ ħ (hopRun κ ħ c t)) - 2 * ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) * (t : ℂ)‖ ≤
      (16 * (2 * κ ^ 2 / ħ ^ 2) * |κ / ħ| * η * t + 2 * n * (2 * κ ^ 2 / ħ ^ 2) * η ^ 2) * t := by
  set K : ℂ := ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) with hK
  set k : ℝ := 2 * κ ^ 2 / ħ ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have hd : ∀ s : ℝ, HasDerivAt (fun r => ip (hopRun κ ħ c r) (crossL κ ħ (hopRun κ ħ c r)) - 2 * K * (r : ℂ))
      ((2 * ip (hopRun κ ħ c s) (speedL κ ħ (speedL κ ħ (hopRun κ ħ c s))) -
        (2 * n : ℂ) * K * ((‖hopRun κ ħ c s (Fin.last n)‖ ^ 2 : ℝ) : ℂ)) - 2 * K) s := fun s => by
    have h1 := cross_mean_moves hħ (hopRun κ ħ c) s (hopRun_moves κ ħ hħ c s)
    have h2 : HasDerivAt (fun r : ℝ => 2 * K * (r : ℂ)) (2 * K) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul (2 * K)
    exact h1.sub h2
  have h := change_le (C := 16 * k * |κ / ħ| * η * t + 2 * n * k * η ^ 2) ht hd (fun s hs => ?_)
  · rw [cross_run_start] at h
    simpa using h
  · have hs0 : 0 ≤ s := hs.1
    have hsub : ∀ r ∈ Set.Icc (0 : ℝ) s, ‖hopRun κ ħ c r 0‖ ≤ η ∧ ‖hopRun κ ħ c r (Fin.last n)‖ ≤ η :=
      fun r hr => hend r ⟨hr.1, hr.2.trans hs.2⟩
    have hS := speedSq_near hħ hs0 c hc0 hcn hsub
    rw [speedSqL_apply] at hS
    have hn2 : ‖hopRun κ ħ c s (Fin.last n)‖ ^ 2 ≤ η ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hend s hs).2 2
    have e : (2 * ip (hopRun κ ħ c s) (speedL κ ħ (speedL κ ħ (hopRun κ ħ c s))) -
        (2 * n : ℂ) * K * ((‖hopRun κ ħ c s (Fin.last n)‖ ^ 2 : ℝ) : ℂ)) - 2 * K =
        2 * (ip (hopRun κ ħ c s) (speedL κ ħ (speedL κ ħ (hopRun κ ħ c s))) - K) -
          (((2 * n * k * ‖hopRun κ ħ c s (Fin.last n)‖ ^ 2 : ℝ)) : ℂ) := by
      rw [hK]; push_cast; ring
    rw [e]
    have hb : ‖(((2 * n * k * ‖hopRun κ ħ c s (Fin.last n)‖ ^ 2 : ℝ)) : ℂ)‖ ≤ 2 * n * k * η ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : (0 : ℝ) ≤ 2 * n * k := by positivity
      exact mul_le_mul_of_nonneg_left hn2 this
    have hst : 8 * k * |κ / ħ| * η * s ≤ 8 * k * |κ / ħ| * η * t := by
      have : 0 ≤ 8 * k * |κ / ħ| * η := by positivity
      exact mul_le_mul_of_nonneg_left hs.2 this
    calc _ ≤ ‖2 * (ip (hopRun κ ħ c s) (speedL κ ħ (speedL κ ħ (hopRun κ ħ c s))) - K)‖ +
          ‖(((2 * n * k * ‖hopRun κ ħ c s (Fin.last n)‖ ^ 2 : ℝ)) : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * (8 * k * |κ / ħ| * η * t) + 2 * n * k * η ^ 2 := by
          rw [norm_mul, Complex.norm_ofNat]
          linarith
      _ = _ := by ring

theorem placeSq_near {κ ħ η t : ℝ} (hħ : ħ ≠ 0) (ht : 0 ≤ t) (hη : 0 ≤ η) (c : Fin (n + 1)) (hc0 : 0 < (c : ℕ))
    (hcn : (c : ℕ) < n)
    (hend : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖hopRun κ ħ c s 0‖ ≤ η ∧ ‖hopRun κ ħ c s (Fin.last n)‖ ≤ η) :
    ‖ip (hopRun κ ħ c t) (placeL (placeL (hopRun κ ħ c t))) - ((place c ^ 2 : ℝ) : ℂ) -
        ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2‖ ≤
      (16 * (2 * κ ^ 2 / ħ ^ 2) * |κ / ħ| * η * t + 2 * n * (2 * κ ^ 2 / ħ ^ 2) * η ^ 2) * t * t := by
  set K : ℂ := ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) with hK
  set k : ℝ := 2 * κ ^ 2 / ħ ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  have hd : ∀ s : ℝ, HasDerivAt (fun r => ip (hopRun κ ħ c r) (placeL (placeL (hopRun κ ħ c r))) - K * (r : ℂ) ^ 2)
      (ip (hopRun κ ħ c s) (crossL κ ħ (hopRun κ ħ c s)) - 2 * K * (s : ℂ)) s := fun s => by
    have h1 := place_sq_moves hħ (hopRun κ ħ c) s (hopRun_moves κ ħ hħ c s)
    rw [← crossL_apply] at h1
    have h2 : HasDerivAt (fun r : ℝ => K * (r : ℂ) ^ 2) (2 * K * (s : ℂ)) s := by
      have := (((hasDerivAt_id s).ofReal_comp).pow 2).const_mul K
      convert this using 1
      simp; ring
    exact h1.sub h2
  have h := change_le (C := (16 * k * |κ / ħ| * η * t + 2 * n * k * η ^ 2) * t) ht hd (fun s hs => ?_)
  · rw [placeSq_run_start] at h
    have e : ip (hopRun κ ħ c t) (placeL (placeL (hopRun κ ħ c t))) - ((place c ^ 2 : ℝ) : ℂ) - K * (t : ℂ) ^ 2 =
        ip (hopRun κ ħ c t) (placeL (placeL (hopRun κ ħ c t))) - K * (t : ℂ) ^ 2 -
          (((place c ^ 2 : ℝ) : ℂ) - K * ((0 : ℝ) : ℂ) ^ 2) := by
      push_cast; ring
    rw [e]
    exact h
  · have hs0 : 0 ≤ s := hs.1
    have hsub : ∀ r ∈ Set.Icc (0 : ℝ) s, ‖hopRun κ ħ c r 0‖ ≤ η ∧ ‖hopRun κ ħ c r (Fin.last n)‖ ≤ η :=
      fun r hr => hend r ⟨hr.1, hr.2.trans hs.2⟩
    have hC := cross_near hħ hs0 hη c hc0 hcn hsub
    have hA : 0 ≤ 16 * k * |κ / ħ| * η := by positivity
    have hB : 0 ≤ 2 * n * k * η ^ 2 := by positivity
    have m1 : 16 * k * |κ / ħ| * η * s ≤ 16 * k * |κ / ħ| * η * t := mul_le_mul_of_nonneg_left hs.2 hA
    have m2 : (16 * k * |κ / ħ| * η * s + 2 * n * k * η ^ 2) * s ≤
        (16 * k * |κ / ħ| * η * t + 2 * n * k * η ^ 2) * t :=
      mul_le_mul (by linarith) hs.2 hs0 (by positivity)
    exact hC.trans m2

theorem placeSpread_eq_reads {ψ : Fin (n + 1) → ℂ} (hψ : count ψ = 1) :
    ((placeSpread ψ : ℝ) : ℂ) = ip ψ (placeL (placeL ψ)) - (ip ψ (placeL ψ)) ^ 2 := by
  have hX2 : ip ψ (placeL (placeL ψ)) = ((∑ i, place i ^ 2 * ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [placeL_apply, ip, placeRead]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show conj (ψ i) * ((place i : ℂ) * ((place i : ℂ) * ψ i)) = (place i : ℂ) ^ 2 * (conj (ψ i) * ψ i) by ring,
      Complex.conj_mul']
  have hX : ip ψ (placeL ψ) = (meanPlace ψ : ℂ) := by rw [placeL_apply, ip_placeRead]
  have hc : ∑ i, ‖ψ i‖ ^ 2 = 1 := hψ
  have hS : placeSpread ψ = (∑ i, place i ^ 2 * ‖ψ i‖ ^ 2) - meanPlace ψ ^ 2 := by
    unfold placeSpread
    have e : ∀ i, (place i - meanPlace ψ) ^ 2 * ‖ψ i‖ ^ 2 =
        place i ^ 2 * ‖ψ i‖ ^ 2 - 2 * meanPlace ψ * (place i * ‖ψ i‖ ^ 2) + meanPlace ψ ^ 2 * ‖ψ i‖ ^ 2 :=
      fun i => by ring
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hc]
    unfold meanPlace
    ring
  rw [hX2, hX, hS]
  push_cast
  ring

theorem run_spread_near {κ ħ η t : ℝ} (hħ : ħ ≠ 0) (ht : 0 ≤ t) (hη : 0 ≤ η) (c : Fin (n + 1))
    (hc0 : 0 < (c : ℕ)) (hcn : (c : ℕ) < n)
    (hend : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖hopRun κ ħ c s 0‖ ≤ η ∧ ‖hopRun κ ħ c s (Fin.last n)‖ ≤ η) :
    |placeSpread (hopRun κ ħ c t) - 2 * κ ^ 2 * t ^ 2 / ħ ^ 2| ≤
      (16 * (2 * κ ^ 2 / ħ ^ 2) * |κ / ħ| * η * t + 2 * n * (2 * κ ^ 2 / ħ ^ 2) * η ^ 2) * t * t +
        (2 * κ ^ 2 / ħ ^ 2 * η * t * t) * (2 * place c + 2 * κ ^ 2 / ħ ^ 2 * η * t * t) := by
  set ψ := hopRun κ ħ c t
  set K : ℂ := ((2 * κ ^ 2 / ħ ^ 2 : ℝ) : ℂ) with hK
  set e : ℝ := 2 * κ ^ 2 / ħ ^ 2 * η * t * t
  have hP := placeSq_near hħ ht hη c hc0 hcn hend
  have hM := place_mean_near hħ ht hη c hend
  have hpc : 0 ≤ place c := by unfold place; positivity
  set X2 := ip ψ (placeL (placeL ψ))
  set M := ip ψ (placeL ψ)
  set C : ℂ := ((place c : ℝ) : ℂ)
  have hsp := placeSpread_eq_reads (hopRun_count κ ħ hħ c t)
  have habs : |placeSpread ψ - 2 * κ ^ 2 * t ^ 2 / ħ ^ 2| =
      ‖(X2 - ((place c ^ 2 : ℝ) : ℂ) - K * (t : ℂ) ^ 2) - (M - C) * (M + C)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    congr 1
    push_cast
    rw [hsp, hK]
    push_cast
    ring
  rw [habs]
  have hMC : ‖M + C‖ ≤ e + 2 * place c := by
    have : M + C = (M - C) + 2 * C := by ring
    rw [this]
    calc _ ≤ ‖M - C‖ + ‖2 * C‖ := norm_add_le _ _
      _ ≤ e + 2 * place c := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpc]
          linarith
  have he : 0 ≤ e := by positivity
  have hprod : ‖(M - C) * (M + C)‖ ≤ e * (2 * place c + e) := by
    rw [norm_mul]
    calc _ ≤ e * (e + 2 * place c) := mul_le_mul hM hMC (norm_nonneg _) he
      _ = _ := by ring
  calc _ ≤ ‖X2 - ((place c ^ 2 : ℝ) : ℂ) - K * (t : ℂ) ^ 2‖ + ‖(M - C) * (M + C)‖ := norm_sub_le _ _
    _ ≤ _ := add_le_add hP hprod

end RecognitionPhysics.Derivation.Foundation.PostingSpread
