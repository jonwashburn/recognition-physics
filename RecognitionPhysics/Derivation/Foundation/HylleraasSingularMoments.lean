import RecognitionPhysics.Derivation.Foundation.HylleraasLogConstants

namespace RecognitionPhysics.Derivation.Foundation.HylleraasSingularMoments

open MeasureTheory Set Real HylleraasMoments HylleraasPolyIntegral HylleraasPolyList HPoly
  HylleraasLogConstants

noncomputable section

theorem Lr_zero : Lr 0 = 0 := by simp [Lr]

theorem Lr_nonneg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : 0 ≤ Lr y := by
  unfold Lr
  apply Real.log_nonneg
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem Lr_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) : Lr y ≤ 2 * y / (1 - y) := by
  unfold Lr
  have h1 : 0 < 1 - y := by linarith
  calc log ((1 + y) / (1 - y)) ≤ (1 + y) / (1 - y) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) h1)
    _ = 2 * y / (1 - y) := by rw [div_sub_one h1.ne']; ring

theorem Lr_div_eq {s u : ℝ} (hu : 0 ≤ u) (hus : u < s) :
    Lr (u / s) = log (s + u) - log (s - u) := by
  have hs : 0 < s := lt_of_le_of_lt hu hus
  rw [Lr, one_add_div hs.ne', one_sub_div hs.ne', div_div_div_cancel_right₀ hs.ne',
    Real.log_div (by linarith : (0 : ℝ) < s + u).ne' (sub_pos.2 hus).ne']

theorem Lr_integrableOn {s : ℝ} (hs : 0 < s) : IntegrableOn (fun u => Lr (u / s)) (Ioo 0 s) := by
  have h1 : IntervalIntegrable (fun u => log (s + u)) volume 0 s := by
    refine IntervalIntegrable.log (by fun_prop) fun u hu => ?_
    rw [uIcc_of_le hs.le] at hu
    exact (by linarith [hu.1] : (0 : ℝ) < s + u).ne'
  have h2 : IntervalIntegrable (fun u => log (s - u)) volume 0 s := by
    have := (intervalIntegral.intervalIntegrable_log' (a := s) (b := 0)).comp_sub_left s
    rwa [sub_self, sub_zero] at this
  refine ((h1.sub h2).1.mono_set Ioo_subset_Ioc_self).congr_fun (fun u hu => ?_) measurableSet_Ioo
  exact (Lr_div_eq hu.1.le hu.2).symm

theorem Lr_div_div_le {s u : ℝ} (hu : 0 < u) (hus : u < s) :
    Lr (u / s) / u ≤ 4 / s + 2 / s * Lr (u / s) := by
  have hs : 0 < s := hu.trans hus
  have hu' : u ≠ 0 := hu.ne'
  have hs' : s ≠ 0 := hs.ne'
  have hy0 : 0 < u / s := div_pos hu hs
  have hy1 : u / s < 1 := (div_lt_one hs).2 hus
  have hL := Lr_nonneg hy0.le hy1
  have key : Lr (u / s) / (u / s) ≤ 4 + 2 * Lr (u / s) := by
    rw [div_le_iff₀ hy0]
    rcases le_or_gt (u / s) (1 / 2) with h | h
    · have hle := Lr_le hy0.le hy1
      have h2 : 2 * (u / s) / (1 - u / s) ≤ 4 * (u / s) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      nlinarith [mul_nonneg hL hy0.le]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * (u / s) - 1) hL]
  have e1 : Lr (u / s) / u = 1 / s * (Lr (u / s) / (u / s)) := by field_simp
  have e2 : 4 / s + 2 / s * Lr (u / s) = 1 / s * (4 + 2 * Lr (u / s)) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key (by positivity)

theorem Lr_pow_integrableOn (C : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u => u ^ C / u * Lr (u / s)) (Ioo 0 s) := by
  have hLm : Measurable Lr := by
    show Measurable fun y : ℝ => Real.log ((1 + y) / (1 - y))
    fun_prop
  have hmeas : Measurable fun u : ℝ => u ^ C / u * Lr (u / s) := by fun_prop
  cases C with
  | zero =>
    refine Integrable.mono' (((show Continuous fun _ : ℝ => (4 / s : ℝ) from
      continuous_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self).add
      ((Lr_integrableOn hs).const_mul (2 / s))) hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
    have hL := Lr_nonneg (div_pos hu.1 hs).le ((div_lt_one hs).2 hu.2)
    show ‖u ^ 0 / u * Lr (u / s)‖ ≤ 4 / s + 2 / s * Lr (u / s)
    rw [Real.norm_eq_abs, pow_zero, one_div, inv_mul_eq_div,
      abs_of_nonneg (div_nonneg hL hu.1.le)]
    exact Lr_div_div_le hu.1 hu.2
  | succ C =>
    refine Integrable.mono' ((Lr_integrableOn hs).const_mul (s ^ C)) hmeas.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
    have hL := Lr_nonneg (div_pos hu.1 hs).le ((div_lt_one hs).2 hu.2)
    rw [pow_succ, mul_div_cancel_right₀ _ hu.1.ne', Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (pow_nonneg hu.1.le C) hL)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1.le hu.2.le C) hL

def Lval (C : ℕ) : ℝ := if C = 0 then lpi else lam (C - 1)

theorem Lr_pow_integral (C : ℕ) {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioo 0 s, u ^ C / u * Lr (u / s) = s ^ C * Lval C := by
  have hs' : s ≠ 0 := hs.ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
  have h1 : (fun u => u ^ C / u * Lr (u / s)) =
      fun u => s ^ C / s * ((u / s) ^ C / (u / s) * Lr (u / s)) := by
    funext u
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · rw [div_pow]
      field_simp
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun y => y ^ C / y * Lr y) hs', zero_div, div_self hs',
    smul_eq_mul]
  have h2 : ∫ y in (0 : ℝ)..1, y ^ C / y * Lr y = Lval C := by
    rcases C with _ | C
    · simp only [Lval, ↓reduceIte, lpi, pow_zero, one_div, inv_mul_eq_div]
    · rw [Lval, if_neg (Nat.add_one_ne_zero C), Nat.add_sub_cancel, lam]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rcases eq_or_ne y 0 with rfl | hy
      · simp [Lr_zero]
      · simp only [pow_succ, mul_div_cancel_right₀ _ hy]
  rw [h2, ← mul_assoc, div_mul_cancel₀ _ hs']

theorem den_pos {s u t : ℝ} (hu : 0 < u) (hus : u < s) (ht1 : -u ≤ t) (ht2 : t ≤ u) :
    0 < s ^ 2 - t ^ 2 := by
  nlinarith [mul_nonneg (by linarith : 0 ≤ u - t) (by linarith : 0 ≤ t + u),
    mul_pos (by linarith : 0 < s - u) (by linarith : 0 < s + u)]

theorem inv_integral {s u : ℝ} (hu : 0 < u) (hus : u < s) :
    ∫ t in Ioo (-u) u, 1 / (s ^ 2 - t ^ 2) = Lr (u / s) / s := by
  have hs : 0 < s := hu.trans hus
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hderiv : ∀ t ∈ uIcc (-u) u,
      HasDerivAt (fun t => (log (s + t) - log (s - t)) / (2 * s)) (1 / (s ^ 2 - t ^ 2)) t := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    have h1 : s + t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < s + t).ne'
    have h2 : s - t ≠ 0 := (by linarith [ht.2] : (0 : ℝ) < s - t).ne'
    have hd : s ^ 2 - t ^ 2 ≠ 0 := (den_pos hu hus ht.1 ht.2).ne'
    have hs' : s ≠ 0 := hs.ne'
    have d1 : HasDerivAt (fun t => log (s + t)) (1 / (s + t)) t :=
      ((hasDerivAt_id' t).const_add s).log h1
    have d2 : HasDerivAt (fun t => log (s - t)) (-1 / (s - t)) t :=
      ((hasDerivAt_id' t).const_sub s).log h2
    convert (d1.sub d2).div_const (2 * s) using 1
    field_simp
    ring
  have hint : IntervalIntegrable (fun t => 1 / (s ^ 2 - t ^ 2)) volume (-u) u := by
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact (den_pos hu hus ht.1 ht.2).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Lr_div_eq hu.le hus]
  simp only [sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem pow_div_integral_odd (B : ℕ) (hB : B % 2 = 1) {s u : ℝ} (hu : 0 ≤ u) :
    ∫ t in Ioo (-u) u, t ^ B / (s ^ 2 - t ^ 2) = 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hodd : Odd B := Nat.odd_iff.mpr hB
  have h := intervalIntegral.integral_comp_neg (a := -u) (b := u)
    (fun t : ℝ => t ^ B / (s ^ 2 - t ^ 2))
  simp only [neg_neg, hodd.neg_pow, neg_sq, neg_div, intervalIntegral.integral_neg] at h
  linarith

theorem tau_even (i : ℕ) : tau (2 * i) = 2 / (2 * i + 1) := by
  rw [tau, pow_succ, pow_mul, neg_one_sq, one_pow]
  push_cast
  ring

theorem pow_div_integral_even {s u : ℝ} (hu : 0 < u) (hus : u < s) (k : ℕ) :
    ∫ t in Ioo (-u) u, t ^ (2 * k) / (s ^ 2 - t ^ 2) =
      s ^ (2 * k) * (Lr (u / s) / s) -
        ∑ i ∈ Finset.range k, (s ^ 2) ^ (k - 1 - i) * (2 * u ^ (2 * i + 1) / (2 * i + 1)) := by
  have hpt : ∀ t ∈ Ioo (-u) u, t ^ (2 * k) / (s ^ 2 - t ^ 2) =
      s ^ (2 * k) * (1 / (s ^ 2 - t ^ 2)) -
        ∑ i ∈ Finset.range k, (s ^ 2) ^ (k - 1 - i) * t ^ (2 * i) := by
    intro t ht
    have hd : s ^ 2 - t ^ 2 ≠ 0 := (den_pos hu hus ht.1.le ht.2.le).ne'
    have g := geom_sum₂_mul (t ^ 2) (s ^ 2) k
    have e : ∑ i ∈ Finset.range k, (s ^ 2) ^ (k - 1 - i) * t ^ (2 * i) =
        ∑ i ∈ Finset.range k, (t ^ 2) ^ i * (s ^ 2) ^ (k - 1 - i) :=
      Finset.sum_congr rfl fun i _ => by rw [pow_mul]; ring
    rw [e, div_eq_iff hd, sub_mul, mul_assoc, one_div_mul_cancel hd, mul_one, pow_mul, pow_mul]
    linear_combination -g
  have hi1 : IntegrableOn (fun t => s ^ (2 * k) * (1 / (s ^ 2 - t ^ 2))) (Ioo (-u) u) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    refine continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun t ht => ?_)
    exact (den_pos hu hus ht.1 ht.2).ne'
  have hi2 : ∀ i ∈ Finset.range k,
      IntegrableOn (fun t => (s ^ 2) ^ (k - 1 - i) * t ^ (2 * i)) (Ioo (-u) u) := fun i _ =>
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioo_subset_Icc_self
  rw [setIntegral_congr_fun measurableSet_Ioo hpt, integral_sub hi1 (integrable_finset_sum _ hi2),
    integral_const_mul, inv_integral hu hus, integral_finset_sum _ hi2]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, t_moment _ hu.le, tau_even]
  ring

def monoS (A B C : ℕ) (κ s t u : ℝ) : ℝ :=
  s ^ A * t ^ B * u ^ C * exp (-(κ * s)) / ((s ^ 2 - t ^ 2) * u)

def V1 (A B C : ℕ) (κ s u : ℝ) : ℝ :=
  if B % 2 = 1 then 0 else
    s ^ A * exp (-(κ * s)) * (u ^ C / u) *
      (s ^ B * (Lr (u / s) / s) -
        ∑ i ∈ Finset.range (B / 2), (s ^ 2) ^ (B / 2 - 1 - i) * (2 * u ^ (2 * i + 1) / (2 * i + 1)))

theorem mono_t_integrableOn (A B C : ℕ) (κ : ℝ) {s u : ℝ} (hu : 0 < u) (hus : u < s) :
    IntegrableOn (fun t => monoS A B C κ s t u) (Ioo (-u) u) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
  unfold monoS
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
  exact (mul_pos (den_pos hu hus ht.1 ht.2) hu).ne'

theorem mono_t_integral (A B C : ℕ) (κ : ℝ) {s u : ℝ} (hu : 0 < u) (hus : u < s) :
    ∫ t in Ioo (-u) u, monoS A B C κ s t u = V1 A B C κ s u := by
  have e : ∀ t, monoS A B C κ s t u =
      s ^ A * exp (-(κ * s)) * (u ^ C / u) * (t ^ B / (s ^ 2 - t ^ 2)) := fun t => by
    unfold monoS; rw [mul_comm (s ^ 2 - t ^ 2) u, ← div_div]; ring
  simp_rw [e]
  rw [integral_const_mul]
  by_cases hB : B % 2 = 1
  · rw [pow_div_integral_odd B hB hu.le, mul_zero, V1, if_pos hB]
  · obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k := ⟨B / 2, by omega⟩
    rw [pow_div_integral_even hu hus k, V1, if_neg hB, Nat.mul_div_cancel_left k two_pos]

theorem polyQ_cast (B C : ℕ) :
    ((polyQ B C : ℚ) : ℝ) =
      ∑ j ∈ Finset.range (B / 2), (2 : ℝ) / ((2 * j + 1) * (C + 2 * j + 1)) := by
  unfold polyQ
  generalize B / 2 = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [List.range_succ]

def sK (B C : ℕ) : ℝ := if B % 2 = 1 then 0 else Lval C - (polyQ B C : ℝ)

def V2 (A B C : ℕ) (κ s : ℝ) : ℝ := sK B C * (s ^ (A + B + C) / s * exp (-(κ * s)))

theorem pow_mul_pow_eq {u : ℝ} (hu : u ≠ 0) (C m : ℕ) :
    u ^ C / u * u ^ (m + 1) = u ^ (C + m) := by
  rw [pow_succ, pow_add, ← mul_assoc, div_mul_eq_mul_div, div_mul_cancel₀ _ hu]

theorem pow_pow_integrableOn (C m : ℕ) (s : ℝ) :
    IntegrableOn (fun u : ℝ => u ^ C / u * u ^ (m + 1)) (Ioo 0 s) :=
  (((continuous_pow (C + m)).integrableOn_Icc).mono_set Ioo_subset_Icc_self).congr_fun
    (fun u hu => (pow_mul_pow_eq hu.1.ne' C m).symm) measurableSet_Ioo

theorem pow_pow_integral (C m : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in Ioo 0 s, u ^ C / u * u ^ (m + 1) = s ^ (C + m + 1) / ((C + m : ℕ) + 1) := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun u hu => pow_mul_pow_eq hu.1.ne' C m,
    u_moment _ hs]

theorem V1_split (A C k : ℕ) (κ s u : ℝ) :
    V1 A (2 * k) C κ s u =
      s ^ A * exp (-(κ * s)) * (s ^ (2 * k) / s) * (u ^ C / u * Lr (u / s)) -
        ∑ i ∈ Finset.range k, s ^ A * exp (-(κ * s)) * (s ^ 2) ^ (k - 1 - i) * (2 / (2 * i + 1)) *
          (u ^ C / u * u ^ (2 * i + 1)) := by
  have hB : ¬ (2 * k % 2 = 1) := by omega
  rw [V1, if_neg hB, Nat.mul_div_cancel_left k two_pos, mul_sub, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem V1_integrableOn (A B C : ℕ) (κ : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u => V1 A B C κ s u) (Ioo 0 s) := by
  by_cases hB : B % 2 = 1
  · simp only [V1, hB, ↓reduceIte]
    exact integrableOn_zero
  · obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k := ⟨B / 2, by omega⟩
    simp_rw [V1_split]
    exact ((Lr_pow_integrableOn C hs).const_mul _).sub
      (integrable_finset_sum _ fun i _ => (pow_pow_integrableOn C (2 * i) s).const_mul _)

theorem V1_integral (A B C : ℕ) (κ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioo 0 s, V1 A B C κ s u = V2 A B C κ s := by
  by_cases hB : B % 2 = 1
  · simp [V1, V2, sK, hB]
  · obtain ⟨k, rfl⟩ : ∃ k, B = 2 * k := ⟨B / 2, by omega⟩
    simp_rw [V1_split]
    have hP : ∀ i ∈ Finset.range k, IntegrableOn (fun u => s ^ A * exp (-(κ * s)) *
        (s ^ 2) ^ (k - 1 - i) * (2 / (2 * i + 1)) * (u ^ C / u * u ^ (2 * i + 1))) (Ioo 0 s) :=
      fun i _ => (pow_pow_integrableOn C (2 * i) s).const_mul _
    rw [integral_sub ((Lr_pow_integrableOn C hs).const_mul _) (integrable_finset_sum _ hP),
      integral_const_mul, Lr_pow_integral C hs, integral_finset_sum _ hP]
    have hterm : ∀ i ∈ Finset.range k,
        ∫ u in Ioo 0 s, s ^ A * exp (-(κ * s)) * (s ^ 2) ^ (k - 1 - i) * (2 / (2 * i + 1)) *
            (u ^ C / u * u ^ (2 * i + 1)) =
          s ^ A * exp (-(κ * s)) * (s ^ (2 * k + C) / s) *
            (2 / ((2 * i + 1) * (C + 2 * i + 1))) := by
      intro i hi
      have hik := Finset.mem_range.mp hi
      have hpow : (s ^ 2) ^ (k - 1 - i) * s ^ (C + 2 * i + 1) = s ^ (2 * k + C) / s := by
        rw [eq_div_iff hs.ne', ← pow_mul, mul_assoc, ← pow_succ, ← pow_add]
        congr 1
        omega
      rw [integral_const_mul, pow_pow_integral C (2 * i) hs.le, ← hpow]
      have h1 : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
      have h2 : ((C : ℝ) + 2 * i + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, V2, sK, if_neg hB, polyQ_cast,
      Nat.mul_div_cancel_left k two_pos]
    ring

noncomputable def singVal (A B C : ℕ) (κ : ℝ) : ℝ :=
  if B % 2 = 1 then 0 else
    ((if C = 0 then lpi else lam (C - 1)) - (polyQ B C : ℝ)) *
      ((A + B + C - 1).factorial / κ ^ (A + B + C))

theorem singVal_eq (A B C : ℕ) (κ : ℝ) :
    singVal A B C κ = sK B C * ((A + B + C - 1).factorial / κ ^ (A + B + C)) := by
  by_cases hB : B % 2 = 1 <;> simp [singVal, sK, Lval, hB]

theorem V2_integrableOn (A B C : ℕ) (h : 1 ≤ A + B + C) {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun s => V2 A B C κ s) (Ioi 0) := by
  obtain ⟨n, hn⟩ : ∃ n, A + B + C = n + 1 := ⟨A + B + C - 1, by omega⟩
  refine IntegrableOn.congr_fun ((gamma_integrable n hκ).const_mul (sK B C)) (fun s hs => ?_)
    measurableSet_Ioi
  simp only [V2, hn, pow_succ, mul_div_cancel_right₀ _ (mem_Ioi.mp hs).ne']

theorem V2_integral (A B C : ℕ) (h : 1 ≤ A + B + C) {κ : ℝ} (hκ : 0 < κ) :
    ∫ s in Ioi (0 : ℝ), V2 A B C κ s = singVal A B C κ := by
  obtain ⟨n, hn⟩ : ∃ n, A + B + C = n + 1 := ⟨A + B + C - 1, by omega⟩
  have e : ∀ s ∈ Ioi (0 : ℝ), V2 A B C κ s = sK B C * (s ^ n * exp (-(κ * s))) := by
    intro s hs
    simp only [V2, hn, pow_succ, mul_div_cancel_right₀ _ (mem_Ioi.mp hs).ne']
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, gamma_nat n hκ, singVal_eq,
    hn, Nat.add_sub_cancel]

theorem cV2_integrableOn (c : ℝ) (A B C : ℕ) {κ : ℝ} (hκ : 0 < κ) (h : c = 0 ∨ 1 ≤ A + B + C) :
    IntegrableOn (fun s => c * V2 A B C κ s) (Ioi 0) := by
  rcases h with rfl | h
  · simp only [zero_mul]
    exact integrableOn_zero
  · exact (V2_integrableOn A B C h hκ).const_mul c

theorem mono_u_integrableOn (A B C : ℕ) (κ : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u => ∫ t in Ioo (-u) u, monoS A B C κ s t u) (Ioo 0 s) :=
  (V1_integrableOn A B C κ hs).congr_fun (fun u hu => (mono_t_integral A B C κ hu.1 hu.2).symm)
    measurableSet_Ioo

theorem mono_u_integral (A B C : ℕ) (κ : ℝ) {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, monoS A B C κ s t u = V2 A B C κ s := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun u hu => mono_t_integral A B C κ hu.1 hu.2,
    V1_integral A B C κ hs]

theorem mono_s_integrableOn (A B C : ℕ) (h : 1 ≤ A + B + C) {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun s => ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, monoS A B C κ s t u) (Ioi 0) :=
  (V2_integrableOn A B C h hκ).congr_fun (fun s hs => (mono_u_integral A B C κ hs).symm)
    measurableSet_Ioi

theorem mono_singular (A B C : ℕ) (h : 1 ≤ A + B + C) {κ : ℝ} (hκ : 0 < κ) :
    ∫ s in Ioi (0:ℝ), ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u,
        s ^ A * t ^ B * u ^ C * Real.exp (-(κ * s)) / ((s ^ 2 - t ^ 2) * u) = singVal A B C κ := by
  show ∫ s in Ioi (0:ℝ), ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, monoS A B C κ s t u = _
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => mono_u_integral A B C κ hs,
    V2_integral A B C h hκ]

section Sum

variable {ι : Type*} (S : Finset ι) (c : ι → ℝ) (A B C : ι → ℕ) (κ : ℝ)

def spoly (s t u : ℝ) : ℝ := ∑ i ∈ S, c i * monoS (A i) (B i) (C i) κ s t u

theorem spoly_t_integrableOn {s u : ℝ} (hu : 0 < u) (hus : u < s) :
    IntegrableOn (fun t => spoly S c A B C κ s t u) (Ioo (-u) u) := by
  unfold spoly
  exact integrable_finset_sum _ fun i _ =>
    (mono_t_integrableOn (A i) (B i) (C i) κ hu hus).const_mul (c i)

theorem spoly_t_level {s u : ℝ} (hu : 0 < u) (hus : u < s) :
    ∫ t in Ioo (-u) u, spoly S c A B C κ s t u = ∑ i ∈ S, c i * V1 (A i) (B i) (C i) κ s u := by
  unfold spoly
  rw [integral_finset_sum _ fun i _ =>
    (mono_t_integrableOn (A i) (B i) (C i) κ hu hus).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, mono_t_integral _ _ _ _ hu hus]

theorem spoly_u_integrableOn {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun u => ∫ t in Ioo (-u) u, spoly S c A B C κ s t u) (Ioo 0 s) :=
  IntegrableOn.congr_fun
    (integrable_finset_sum S fun i _ => (V1_integrableOn (A i) (B i) (C i) κ hs).const_mul (c i))
    (fun u hu => (spoly_t_level S c A B C κ hu.1 hu.2).symm) measurableSet_Ioo

theorem spoly_u_level {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, spoly S c A B C κ s t u =
      ∑ i ∈ S, c i * V2 (A i) (B i) (C i) κ s := by
  rw [setIntegral_congr_fun measurableSet_Ioo fun u hu => spoly_t_level S c A B C κ hu.1 hu.2,
    integral_finset_sum _ fun i _ => (V1_integrableOn (A i) (B i) (C i) κ hs).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, V1_integral _ _ _ _ hs]

theorem spoly_s_integrableOn (hκ : 0 < κ) (hdeg : ∀ i ∈ S, c i = 0 ∨ 1 ≤ A i + B i + C i) :
    IntegrableOn (fun s => ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, spoly S c A B C κ s t u) (Ioi 0) :=
  IntegrableOn.congr_fun
    (integrable_finset_sum S fun i hi => cV2_integrableOn (c i) (A i) (B i) (C i) hκ (hdeg i hi))
    (fun s hs => (spoly_u_level S c A B C κ hs).symm) measurableSet_Ioi

theorem spoly_s_level (hκ : 0 < κ) (hdeg : ∀ i ∈ S, c i = 0 ∨ 1 ≤ A i + B i + C i) :
    ∫ s in Ioi (0 : ℝ), ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, spoly S c A B C κ s t u =
      ∑ i ∈ S, c i * singVal (A i) (B i) (C i) κ := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun s hs => spoly_u_level S c A B C κ hs,
    integral_finset_sum _ fun i hi => cV2_integrableOn (c i) (A i) (B i) (C i) hκ (hdeg i hi)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_const_mul]
  rcases hdeg i hi with h0 | h1
  · rw [h0, zero_mul, zero_mul]
  · rw [V2_integral _ _ _ h1 hκ]

theorem lintegral_spoly (hκ : 0 < κ) (hdeg : ∀ i ∈ S, c i = 0 ∨ 1 ≤ A i + B i + C i)
    (hnn : ∀ s u t, 0 < u → u < s → -u < t → t < u → 0 ≤ spoly S c A B C κ s t u) :
    ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioo 0 s, ∫⁻ t in Ioo (-u) u,
        ENNReal.ofReal (spoly S c A B C κ s t u) =
      ENNReal.ofReal (∑ i ∈ S, c i * singVal (A i) (B i) (C i) κ) := by
  have ht : ∀ s ∈ Ioi (0 : ℝ), ∀ u ∈ Ioo (0 : ℝ) s,
      ∫⁻ t in Ioo (-u) u, ENNReal.ofReal (spoly S c A B C κ s t u) =
        ENNReal.ofReal (∫ t in Ioo (-u) u, spoly S c A B C κ s t u) := by
    intro s _ u hu
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact spoly_t_integrableOn S c A B C κ hu.1 hu.2
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        hnn s u t hu.1 hu.2 ht.1 ht.2
  have hgnn : ∀ s u, 0 < u → u < s → 0 ≤ ∫ t in Ioo (-u) u, spoly S c A B C κ s t u :=
    fun s u hu hus => setIntegral_nonneg measurableSet_Ioo fun t ht => hnn s u t hu hus ht.1 ht.2
  have hu : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ u in Ioo 0 s, ∫⁻ t in Ioo (-u) u, ENNReal.ofReal (spoly S c A B C κ s t u) =
        ENNReal.ofReal (∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, spoly S c A B C κ s t u) := by
    intro s hs
    rw [setLIntegral_congr_fun measurableSet_Ioo fun u hu => ht s hs u hu,
      ofReal_integral_eq_lintegral_ofReal]
    · exact spoly_u_integrableOn S c A B C κ hs
    · exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => hgnn s u hu.1 hu.2
  have hnn' : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s : ℝ => ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u, spoly S c A B C κ s t u :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      setIntegral_nonneg measurableSet_Ioo fun u hu => hgnn s u hu.1 hu.2
  rw [setLIntegral_congr_fun measurableSet_Ioi hu,
    ← ofReal_integral_eq_lintegral_ofReal (spoly_s_integrableOn S c A B C κ hκ hdeg) hnn',
    spoly_s_level S c A B C κ hκ hdeg]

end Sum

theorem spoly_get (p : HPoly) (κ s t u : ℝ) :
    spoly (Finset.univ : Finset (Fin p.length)) (fun i => ((p.get i).q : ℝ))
        (fun i => (p.get i).A) (fun i => (p.get i).B) (fun i => (p.get i).C) κ s t u =
      eval p s t u * exp (-(κ * s)) / ((s ^ 2 - t ^ 2) * u) := by
  rw [← poly_get p κ s t u]
  unfold spoly poly monoS
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem integral_list_singular (p : HPoly) {κ : ℝ} (hκ : 0 < κ)
    (hdeg : ∀ m ∈ p, m.q = 0 ∨ 1 ≤ m.A + m.B + m.C) :
    ∫ s in Ioi (0:ℝ), ∫ u in Ioo 0 s, ∫ t in Ioo (-u) u,
        eval p s t u * Real.exp (-(κ * s)) / ((s ^ 2 - t ^ 2) * u) =
      (p.map fun m => (m.q : ℝ) * singVal m.A m.B m.C κ).sum := by
  have h := spoly_s_level (Finset.univ : Finset (Fin p.length)) (fun i => ((p.get i).q : ℝ))
    (fun i => (p.get i).A) (fun i => (p.get i).B) (fun i => (p.get i).C) κ hκ
    (fun i _ => (hdeg (p.get i) (List.get_mem p i)).imp (fun h => by simpa using h) id)
  simp only [spoly_get] at h
  rw [h, ← sum_get p (fun m => (m.q : ℝ) * singVal m.A m.B m.C κ)]

theorem lintegral_list_singular (p : HPoly) {κ : ℚ} (hκ : 0 < κ)
    (hdeg : ∀ m ∈ p, m.q = 0 ∨ 1 ≤ m.A + m.B + m.C)
    (hnn : ∀ s u t, 0 < u → u < s → -u < t → t < u → 0 ≤ eval p s t u) :
    ∫⁻ s in Ioi (0:ℝ), ∫⁻ u in Ioo 0 s, ∫⁻ t in Ioo (-u) u,
        ENNReal.ofReal (eval p s t u * Real.exp (-((κ:ℝ) * s)) / ((s ^ 2 - t ^ 2) * u)) =
      ENNReal.ofReal ((p.map fun m => (m.q : ℝ) * singVal m.A m.B m.C κ).sum) := by
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  have h := lintegral_spoly (Finset.univ : Finset (Fin p.length)) (fun i => ((p.get i).q : ℝ))
    (fun i => (p.get i).A) (fun i => (p.get i).B) (fun i => (p.get i).C) (κ : ℝ) hκ'
    (fun i _ => (hdeg (p.get i) (List.get_mem p i)).imp (fun h => by simpa using h) id)
    (fun s u t h1 h2 h3 h4 => by
      rw [spoly_get]
      exact div_nonneg (mul_nonneg (hnn s u t h1 h2 h3 h4) (exp_pos _).le)
        (mul_pos (den_pos h1 h2 h3.le h4.le) h1).le)
  simp only [spoly_get] at h
  rw [h, ← sum_get p (fun m => (m.q : ℝ) * singVal m.A m.B m.C (κ : ℝ))]

theorem singVal_021 : singVal 0 2 1 1 = (lam 0 - 1) * 2 := by
  have hp : polyQ 2 1 = 1 := by decide +kernel
  norm_num [singVal, hp, Nat.factorial]

theorem singVal_200 : singVal 2 0 0 1 = lpi := by
  have hp : polyQ 0 0 = 0 := by decide +kernel
  norm_num [singVal, hp]

end

end RecognitionPhysics.Derivation.Foundation.HylleraasSingularMoments
