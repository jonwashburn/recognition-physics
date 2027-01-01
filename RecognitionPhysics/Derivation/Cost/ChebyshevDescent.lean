import Mathlib
import RecognitionPhysics.Derivation.Cost.FunctionalEquation

namespace RecognitionPhysics.Derivation
namespace Cost
namespace FunctionalEquation

open Filter Topology

noncomputable section

variable (Hf : ℝ → ℝ)

theorem not_logCurvature_of_zero (hzero : ∀ t : ℝ, Hf t = 0) (κ : ℝ) :
    ¬ HasLogCurvature Hf κ := by
  intro hκ
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), κ - 1 < 2 * (Hf t - 1) / t ^ 2 :=
    hκ.eventually (eventually_gt_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  have hbpos : (0 : ℝ) < 2 / (|κ| + 1) := by positivity
  set ε : ℝ := min (δ / 2) (Real.sqrt (2 / (|κ| + 1)) / 2) with hεdef
  have hεpos : 0 < ε := lt_min (by linarith) (by positivity)
  have hd : dist ε (0 : ℝ) < δ := by
    have h1 : ε ≤ δ / 2 := min_le_left _ _
    rw [Real.dist_eq, sub_zero, abs_of_pos hεpos]
    linarith
  have h := hball hd (by simpa using ne_of_gt hεpos)
  rw [hzero ε] at h
  have hεsq : 0 < ε ^ 2 := by positivity
  have hε2 : ε ^ 2 < 2 / (|κ| + 1) := by
    have h2 : ε ≤ Real.sqrt (2 / (|κ| + 1)) / 2 := min_le_right _ _
    have h3 : ε ^ 2 ≤ (Real.sqrt (2 / (|κ| + 1)) / 2) ^ 2 := by
      nlinarith [h2, hεpos, Real.sqrt_nonneg (2 / (|κ| + 1))]
    have h4 : (Real.sqrt (2 / (|κ| + 1)) / 2) ^ 2 = 2 / (|κ| + 1) / 4 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hbpos)]; norm_num
    rw [h4] at h3
    nlinarith [hbpos]
  have hkey : |κ| + 1 < 2 / ε ^ 2 := by
    rw [lt_div_iff₀ hεsq]
    rw [lt_div_iff₀ (show (0 : ℝ) < |κ| + 1 by positivity)] at hε2
    nlinarith [hε2]
  have habs : -|κ| ≤ κ := neg_abs_le κ
  have hval : 2 * ((0 : ℝ) - 1) / ε ^ 2 = -(2 / ε ^ 2) := by ring
  rw [hval] at h
  linarith

theorem tendsto_one_of_hasLogCurvature {κ : ℝ} (hκ : HasLogCurvature Hf κ) :
    Tendsto Hf (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have ht2 : Tendsto (fun t : ℝ => t ^ 2 / 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t ^ 2 / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using ((continuous_pow 2).div_const 2).tendsto (0 : ℝ)
    exact h.mono_left nhdsWithin_le_nhds
  have hprod := ht2.mul hκ
  rw [zero_mul] at hprod
  have hcongr : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      t ^ 2 / 2 * (2 * (Hf t - 1) / t ^ 2) = Hf t - 1 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    field_simp
  have hsub : Tendsto (fun t : ℝ => Hf t - 1) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hprod.congr' hcongr
  simpa using hsub.add (tendsto_const_nhds (x := (1 : ℝ)) (f := 𝓝[≠] (0 : ℝ)))

theorem dAlembert_zero_of_germ
    (hdA : ∀ t u, Hf (t + u) + Hf (t - u) = 2 * Hf t * Hf u)
    {κ : ℝ} (hκ : HasLogCurvature Hf κ) : Hf 0 = 1 := by
  have hsplit : ∀ t : ℝ, Hf t * (1 - Hf 0) = 0 := by
    intro t
    have h := hdA t 0
    simp only [add_zero, sub_zero] at h
    nlinarith [h]
  by_contra hne
  have hzero : ∀ t : ℝ, Hf t = 0 := by
    intro t
    rcases mul_eq_zero.mp (hsplit t) with h1 | h2
    · exact h1
    · exact absurd (by linarith : Hf 0 = 1) hne
  exact not_logCurvature_of_zero Hf hzero κ hκ

theorem dAlembert_zero_of_logCurvature
    (hdA : ∀ t u, Hf (t + u) + Hf (t - u) = 2 * Hf t * Hf u)
    (hκ : HasLogCurvature Hf 1) : Hf 0 = 1 :=
  dAlembert_zero_of_germ Hf hdA hκ

theorem dAlembert_doubling
    (hdA : ∀ t u, Hf (t + u) + Hf (t - u) = 2 * Hf t * Hf u)
    (h0 : Hf 0 = 1) (s : ℝ) : Hf (2 * s) = 2 * Hf s ^ 2 - 1 := by
  have h := hdA s s
  rw [show s + s = 2 * s by ring, sub_self, h0] at h
  nlinarith [h]

theorem logCurvature_window (hκ : HasLogCurvature Hf 1) :
    ∃ δ > 0, ∀ s : ℝ, s ≠ 0 → |s| < δ → 1 ≤ Hf s := by
  have hgt : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (1 / 2 : ℝ) < 2 * (Hf t - 1) / t ^ 2 :=
    hκ.eventually (eventually_gt_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hgt
  obtain ⟨δ, hδ, hball⟩ := hgt
  refine ⟨δ, hδ, fun s hs hlt => ?_⟩
  have hd : dist s (0 : ℝ) < δ := by simpa [Real.dist_eq] using hlt
  have hq : (1 / 2 : ℝ) < 2 * (Hf s - 1) / s ^ 2 := hball hd hs
  have hs2 : 0 < s ^ 2 := by positivity
  rw [lt_div_iff₀ hs2] at hq
  nlinarith [hq, hs2]

private theorem cosh_double (x : ℝ) :
    Real.cosh (2 * x) = 2 * Real.cosh x ^ 2 - 1 := by
  rw [Real.cosh_two_mul]
  nlinarith [Real.cosh_sq_sub_sinh_sq x]

theorem chebyshev_iterate
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1)
    (s : ℝ) (hs : 1 ≤ Hf s) :
    ∀ n : ℕ, Hf (2 ^ n * s) = Real.cosh (2 ^ n * Real.arcosh (Hf s)) := by
  intro n
  induction n with
  | zero => simpa using (Real.cosh_arcosh hs).symm
  | succ n ih =>
      have hstep : Hf (2 ^ (n + 1) * s) = 2 * Hf (2 ^ n * s) ^ 2 - 1 := by
        have h := hdbl (2 ^ n * s)
        rw [show (2 : ℝ) ^ (n + 1) * s = 2 * (2 ^ n * s) by ring]
        exact h
      rw [hstep, ih, show (2 : ℝ) ^ (n + 1) * Real.arcosh (Hf s)
        = 2 * (2 ^ n * Real.arcosh (Hf s)) by ring, cosh_double]

theorem chebyshev_zero_value
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1) :
    Hf 0 = 1 ∨ Hf 0 = -(1/2) := by
  have h := hdbl 0
  rw [mul_zero] at h
  have hfac : (Hf 0 - 1) * (2 * Hf 0 + 1) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linarith
  · right; linarith

theorem dAlembert_iterate
    (hdA : ∀ t u, Hf (t + u) + Hf (t - u) = 2 * Hf t * Hf u)
    (h0 : Hf 0 = 1) (s : ℝ) (hs : 1 ≤ Hf s) :
    ∀ n : ℕ, Hf (2 ^ n * s) = Real.cosh (2 ^ n * Real.arcosh (Hf s)) :=
  chebyshev_iterate Hf (dAlembert_doubling Hf hdA h0) s hs

private theorem tendsto_sinh_div_one :
    Tendsto (fun u : ℝ => Real.sinh u / u) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh (Real.cosh 0) 0 := Real.hasDerivAt_sinh 0
  rw [Real.cosh_zero] at hd
  have h := hasDerivAt_iff_tendsto_slope.mp hd
  refine Tendsto.congr ?_ h
  intro u
  simp [slope_def_field, Real.sinh_zero, div_eq_inv_mul]

theorem cosh_hasLogCurvature_one : HasLogCurvature Real.cosh 1 := by
  have hhalf : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Tendsto (fun t : ℝ => t / 2) (𝓝 (0 : ℝ)) (𝓝 (0 / 2)) :=
        (continuous_id.div_const 2).tendsto 0
      rw [zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_ne_zero ht two_ne_zero
  have hratio : Tendsto (fun t : ℝ => Real.sinh (t / 2) / (t / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := tendsto_sinh_div_one.comp hhalf
  have hsq := hratio.mul hratio
  rw [mul_one] at hsq
  refine Tendsto.congr' ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htne : t ≠ 0 := ht
  have hcosh : Real.cosh t - 1 = 2 * Real.sinh (t / 2) ^ 2 := by
    have h := Real.cosh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    nlinarith [Real.cosh_sq_sub_sinh_sq (t / 2)]
  show Real.sinh (t / 2) / (t / 2) * (Real.sinh (t / 2) / (t / 2))
      = 2 * (Real.cosh t - 1) / t ^ 2
  rw [hcosh]
  field_simp

theorem dAlembert_cosh_comp_additive (A : ℝ → ℝ)
    (hA : ∀ x y : ℝ, A (x + y) = A x + A y) :
    ∀ t u, (Real.cosh (A (t + u)) + Real.cosh (A (t - u)))
      = 2 * Real.cosh (A t) * Real.cosh (A u) := by
  have hA0 : A 0 = 0 := by
    have h := hA 0 0
    simp at h
    linarith
  have hAneg : ∀ x : ℝ, A (-x) = -A x := by
    intro x
    have h := hA x (-x)
    rw [add_neg_cancel, hA0] at h
    linarith
  have hAsub : ∀ x y : ℝ, A (x - y) = A x - A y := by
    intro x y
    rw [sub_eq_add_neg, hA, hAneg]
    ring
  intro t u
  rw [hA, hAsub, Real.cosh_add, Real.cosh_sub]
  ring

theorem chebyshev_branch_descends
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1)
    (s : ℝ) (h : Hf s < 1) : |Hf (s / 2)| < 1 := by
  have hs : Hf s = 2 * Hf (s / 2) ^ 2 - 1 := by
    have h2 := hdbl (s / 2)
    rwa [show 2 * (s / 2) = s by ring] at h2
  have hsq : Hf (s / 2) ^ 2 < 1 := by nlinarith [hs, h]
  rcases abs_cases (Hf (s / 2)) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> nlinarith [hsq]

theorem chebyshev_dyadic_dichotomy
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1) (t : ℝ) :
    (∀ n : ℕ, 1 ≤ Hf (t / 2 ^ n)) ∨
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → |Hf (t / 2 ^ n)| < 1) := by
  by_cases hall : ∀ n : ℕ, 1 ≤ Hf (t / 2 ^ n)
  · exact Or.inl hall
  · right
    push_neg at hall
    obtain ⟨n₀, hn₀⟩ := hall
    have key : ∀ k : ℕ, |Hf (t / 2 ^ (n₀ + 1 + k))| < 1 := by
      intro k
      induction k with
      | zero =>
          have hstep := chebyshev_branch_descends Hf hdbl (t / 2 ^ n₀) hn₀
          rwa [show t / 2 ^ n₀ / 2 = t / 2 ^ (n₀ + 1 + 0) by
            rw [show n₀ + 1 + 0 = n₀ + 1 from by omega, pow_succ, div_div]] at hstep
      | succ k ih =>
          have hlt : Hf (t / 2 ^ (n₀ + 1 + k)) < 1 := lt_of_abs_lt ih
          have hstep := chebyshev_branch_descends Hf hdbl (t / 2 ^ (n₀ + 1 + k)) hlt
          rwa [show t / 2 ^ (n₀ + 1 + k) / 2 = t / 2 ^ (n₀ + 1 + (k + 1)) by
            rw [show n₀ + 1 + (k + 1) = (n₀ + 1 + k) + 1 from by omega, pow_succ,
              div_div]] at hstep
    refine ⟨n₀ + 1, ?_⟩
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = n₀ + 1 + k := ⟨n - (n₀ + 1), by omega⟩
    exact key k

private theorem tendsto_dyadic_punctured (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun n : ℕ => a / 2 ^ n) atTop (𝓝[≠] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have h2 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h := h2.const_mul a
    simpa [div_eq_mul_inv, mul_pow, one_div] using h
  · filter_upwards with n
    exact div_ne_zero ha (by positivity)

private theorem tendsto_samples_one {κ : ℝ} (hκ : HasLogCurvature Hf κ)
    (t : ℝ) (ht : t ≠ 0) : Tendsto (fun n : ℕ => Hf (t / 2 ^ n)) atTop (𝓝 1) := by
  have hne : ∀ n : ℕ, t / 2 ^ n ≠ 0 := fun n => div_ne_zero ht (by positivity)
  have hq : Tendsto (fun n : ℕ => 2 * (Hf (t / 2 ^ n) - 1) / (t / 2 ^ n) ^ 2)
      atTop (𝓝 κ) := hκ.comp (tendsto_dyadic_punctured t ht)
  have hsq : Tendsto (fun n : ℕ => (t / 2 ^ n) ^ 2 / 2) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => t / 2 ^ n) atTop (𝓝 0) :=
      tendsto_nhdsWithin_iff.mp (tendsto_dyadic_punctured t ht) |>.1
    have := (h.pow 2).div_const 2
    simpa using this
  have hprod := hsq.mul hq
  rw [zero_mul] at hprod
  have hcongr : ∀ n : ℕ,
      (t / 2 ^ n) ^ 2 / 2 * (2 * (Hf (t / 2 ^ n) - 1) / (t / 2 ^ n) ^ 2)
        = Hf (t / 2 ^ n) - 1 := by
    intro n
    have := hne n
    field_simp
  have hsub : Tendsto (fun n : ℕ => Hf (t / 2 ^ n) - 1) atTop (𝓝 0) :=
    Tendsto.congr hcongr hprod
  have := hsub.add (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ)))
  simpa using this

private theorem tendsto_sin_div_one :
    Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hd : HasDerivAt Real.sin (Real.cos 0) 0 := Real.hasDerivAt_sin 0
  rw [Real.cos_zero] at hd
  have h := hasDerivAt_iff_tendsto_slope.mp hd
  refine Tendsto.congr ?_ h
  intro u
  simp [slope_def_field, Real.sin_zero, div_eq_inv_mul]

theorem cos_hasLogCurvature_neg_one : HasLogCurvature Real.cos (-1) := by
  have hhalf : Tendsto (fun t : ℝ => t / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Tendsto (fun t : ℝ => t / 2) (𝓝 (0 : ℝ)) (𝓝 (0 / 2)) :=
        (continuous_id.div_const 2).tendsto 0
      rw [zero_div] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_ne_zero ht two_ne_zero
  have hratio : Tendsto (fun t : ℝ => Real.sin (t / 2) / (t / 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 1) := tendsto_sin_div_one.comp hhalf
  have hsq := hratio.mul hratio
  rw [mul_one] at hsq
  have hneg := hsq.neg
  refine Tendsto.congr' ?_ hneg
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htne : t ≠ 0 := ht
  have hcos : Real.cos t - 1 = -(2 * Real.sin (t / 2) ^ 2) := by
    have h := Real.cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  show -(Real.sin (t / 2) / (t / 2) * (Real.sin (t / 2) / (t / 2)))
      = 2 * (Real.cos t - 1) / t ^ 2
  rw [hcos]
  field_simp

theorem chebyshev_iterate_cos
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1)
    (s : ℝ) (h1 : -1 ≤ Hf s) (h2 : Hf s ≤ 1) :
    ∀ n : ℕ, Hf (2 ^ n * s) = Real.cos (2 ^ n * Real.arccos (Hf s)) := by
  intro n
  induction n with
  | zero => simpa using (Real.cos_arccos h1 h2).symm
  | succ n ih =>
      have hstep : Hf (2 ^ (n + 1) * s) = 2 * Hf (2 ^ n * s) ^ 2 - 1 := by
        have h := hdbl (2 ^ n * s)
        rw [show (2 : ℝ) ^ (n + 1) * s = 2 * (2 ^ n * s) by ring]
        exact h
      rw [hstep, ih, show (2 : ℝ) ^ (n + 1) * Real.arccos (Hf s)
        = 2 * (2 ^ n * Real.arccos (Hf s)) by ring, Real.cos_two_mul]

theorem chebyshev_cosh_branch
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1)
    {κ : ℝ} (hκ : HasLogCurvature Hf κ) (t : ℝ) (ht : t ≠ 0)
    (N : ℕ) (hall : ∀ n : ℕ, N ≤ n → 1 ≤ Hf (t / 2 ^ n)) :
    0 ≤ κ ∧ Hf t = Real.cosh (Real.sqrt κ * t) := by
  have hrep : ∀ n : ℕ, N ≤ n →
      Hf t = Real.cosh (2 ^ n * Real.arcosh (Hf (t / 2 ^ n))) := by
    intro n hn
    have h := chebyshev_iterate Hf hdbl (t / 2 ^ n) (hall n hn) n
    rwa [show (2 : ℝ) ^ n * (t / 2 ^ n) = t by field_simp] at h
  set c : ℝ := 2 ^ N * Real.arcosh (Hf (t / 2 ^ N)) with hc
  have hcnn : 0 ≤ c := by
    have := Real.arcosh_nonneg (hall N le_rfl)
    positivity
  have hconst : ∀ n : ℕ, N ≤ n → 2 ^ n * Real.arcosh (Hf (t / 2 ^ n)) = c := by
    intro n hn
    have hnn : 0 ≤ 2 ^ n * Real.arcosh (Hf (t / 2 ^ n)) := by
      have := Real.arcosh_nonneg (hall n hn)
      positivity
    have heq : Real.cosh (2 ^ n * Real.arcosh (Hf (t / 2 ^ n))) = Real.cosh c := by
      rw [← hrep n hn, ← hrep N le_rfl]
    exact Real.cosh_injOn hnn hcnn heq
  have hsampleval : ∀ n : ℕ, N ≤ n → Hf (t / 2 ^ n) = Real.cosh (c / 2 ^ n) := by
    intro n hn
    have h := hconst n hn
    have harc : Real.arcosh (Hf (t / 2 ^ n)) = c / 2 ^ n := by
      field_simp at h ⊢
      linarith [h]
    rw [← harc, Real.cosh_arcosh (hall n hn)]
  have hlim1 :
      Tendsto (fun n : ℕ => 2 * (Hf (t / 2 ^ n) - 1) / (t / 2 ^ n) ^ 2) atTop (𝓝 κ) :=
    hκ.comp (tendsto_dyadic_punctured t ht)
  rcases eq_or_lt_of_le hcnn with hc0 | hcpos
  · have hκ0 : κ = 0 := by
      have hzero : ∀ᶠ n : ℕ in atTop,
          2 * (Hf (t / 2 ^ n) - 1) / (t / 2 ^ n) ^ 2 = 0 := by
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [hsampleval n hn, ← hc0]
        simp
      have hz : Tendsto (fun n : ℕ => 2 * (Hf (t / 2 ^ n) - 1) / (t / 2 ^ n) ^ 2)
          atTop (𝓝 0) :=
        Tendsto.congr' (hzero.mono fun n h => h.symm) tendsto_const_nhds
      exact tendsto_nhds_unique hlim1 hz
    refine ⟨le_of_eq hκ0.symm, ?_⟩
    rw [hrep N le_rfl, ← hc, ← hc0, hκ0]
    simp
  · have hA :
        Tendsto (fun n : ℕ => 2 * (Real.cosh (c / 2 ^ n) - 1) / (c / 2 ^ n) ^ 2)
          atTop (𝓝 1) :=
      cosh_hasLogCurvature_one.comp (tendsto_dyadic_punctured c (ne_of_gt hcpos))
    have hB :
        Tendsto (fun n : ℕ =>
            (2 * (Real.cosh (c / 2 ^ n) - 1) / (c / 2 ^ n) ^ 2) * (c ^ 2 / t ^ 2))
          atTop (𝓝 (1 * (c ^ 2 / t ^ 2))) := hA.mul_const _
    have hEq : ∀ᶠ n : ℕ in atTop,
        2 * (Hf (t / 2 ^ n) - 1) / (t / 2 ^ n) ^ 2 =
          (2 * (Real.cosh (c / 2 ^ n) - 1) / (c / 2 ^ n) ^ 2) * (c ^ 2 / t ^ 2) := by
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [hsampleval n hn]
      have hcn : (c / 2 ^ n) ≠ 0 := div_ne_zero (ne_of_gt hcpos) (by positivity)
      have htn : (t / 2 ^ n) ≠ 0 := div_ne_zero ht (by positivity)
      field_simp
    have hfinal := tendsto_nhds_unique hlim1
      (Tendsto.congr' (hEq.mono fun n h => h.symm) hB)
    have ht2 : (0 : ℝ) < t ^ 2 := by positivity
    have hκval : κ = c ^ 2 / t ^ 2 := by linarith [hfinal]
    have hκpos : 0 < κ := by
      rw [hκval]; exact div_pos (by positivity) ht2
    have hct : c ^ 2 = κ * t ^ 2 := by
      rw [hκval]; field_simp
    have hcabs : c = Real.sqrt κ * |t| := by
      have h1 : c = Real.sqrt (c ^ 2) := (Real.sqrt_sq hcnn).symm
      rw [h1, hct, Real.sqrt_mul (le_of_lt hκpos), Real.sqrt_sq_eq_abs]
    refine ⟨le_of_lt hκpos, ?_⟩
    rw [hrep N le_rfl, ← hc, hcabs,
      show Real.sqrt κ * |t| = |Real.sqrt κ * t| by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)], Real.cosh_abs]

theorem chebyshev_cos_branch
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1)
    {κ : ℝ} (hκ : HasLogCurvature Hf κ) (t : ℝ) (ht : t ≠ 0)
    (N : ℕ) (hall : ∀ n : ℕ, N ≤ n → |Hf (t / 2 ^ n)| < 1) :
    κ ≤ 0 ∧ Hf t = Real.cos (Real.sqrt (-κ) * t) := by
  have hne : ∀ n : ℕ, t / 2 ^ n ≠ 0 := fun n => div_ne_zero ht (by positivity)
  set θ : ℕ → ℝ := fun n => Real.arccos (Hf (t / 2 ^ n)) with hθ
  have hlt1 : ∀ n : ℕ, N ≤ n → Hf (t / 2 ^ n) < 1 := fun n hn => lt_of_abs_lt (hall n hn)
  have hgen1 : ∀ n : ℕ, N ≤ n → -1 ≤ Hf (t / 2 ^ n) := by
    intro n hn
    have := neg_lt_of_abs_lt (hall n hn)
    linarith
  have hθpos : ∀ n : ℕ, N ≤ n → 0 < θ n := fun n hn => Real.arccos_pos.mpr (hlt1 n hn)
  have hrep : ∀ n : ℕ, N ≤ n → Hf t = Real.cos (2 ^ n * θ n) := by
    intro n hn
    have h := chebyshev_iterate_cos Hf hdbl (t / 2 ^ n) (hgen1 n hn)
      (le_of_lt (hlt1 n hn)) n
    rwa [show (2 : ℝ) ^ n * (t / 2 ^ n) = t by field_simp] at h
  have hq : Tendsto (fun n : ℕ => 2 * (Hf (t / 2 ^ n) - 1) / (t / 2 ^ n) ^ 2)
      atTop (𝓝 κ) := hκ.comp (tendsto_dyadic_punctured t ht)
  have hθzero : Tendsto θ atTop (𝓝 0) := by
    have hcont : Tendsto Real.arccos (𝓝 1) (𝓝 (Real.arccos 1)) :=
      Real.continuous_arccos.tendsto 1
    rw [Real.arccos_one] at hcont
    exact hcont.comp (tendsto_samples_one Hf hκ t ht)
  have hθpunct : Tendsto θ atTop (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hθzero
    filter_upwards [eventually_ge_atTop N] with n hn
    exact ne_of_gt (hθpos n hn)
  have hbr : Tendsto (fun n : ℕ => 2 * (Real.cos (θ n) - 1) / θ n ^ 2) atTop (𝓝 (-1)) :=
    cos_hasLogCurvature_neg_one.comp hθpunct
  set r : ℕ → ℝ := fun n => (2 ^ n * θ n / t) ^ 2 with hr
  have hfact : ∀ᶠ n : ℕ in atTop,
      2 * (Hf (t / 2 ^ n) - 1) / (t / 2 ^ n) ^ 2
        = (2 * (Real.cos (θ n) - 1) / θ n ^ 2) * r n := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcosθ : Real.cos (θ n) = Hf (t / 2 ^ n) := by
      rw [hθ]; exact Real.cos_arccos (hgen1 n hn) (le_of_lt (hlt1 n hn))
    have hθn : θ n ≠ 0 := ne_of_gt (hθpos n hn)
    have htn : t / 2 ^ n ≠ 0 := hne n
    rw [hcosθ, hr]
    field_simp
  have hrlim : Tendsto r atTop (𝓝 (-κ)) := by
    have h : Tendsto (fun n : ℕ =>
        (2 * (Hf (t / 2 ^ n) - 1) / (t / 2 ^ n) ^ 2)
          / (2 * (Real.cos (θ n) - 1) / θ n ^ 2)) atTop (𝓝 (κ / (-1))) :=
      hq.div hbr (by norm_num)
    rw [div_neg, div_one] at h
    refine Tendsto.congr' ?_ h
    filter_upwards [hfact, hbr.eventually (eventually_ne_nhds (by norm_num : (-1 : ℝ) ≠ 0))]
      with n hn hne'
    rw [hn, mul_comm (2 * (Real.cos (θ n) - 1) / θ n ^ 2) (r n),
      mul_div_assoc, div_self hne', mul_one]
  have hκnp : κ ≤ 0 := by
    have hnn : 0 ≤ -κ := ge_of_tendsto' hrlim (fun n => by rw [hr]; positivity)
    linarith
  refine ⟨hκnp, ?_⟩
  have hexp : Tendsto (fun n : ℕ => 2 ^ n * θ n) atTop (𝓝 (Real.sqrt (-κ) * |t|)) := by
    have hsq : Tendsto (fun n : ℕ => Real.sqrt (r n * t ^ 2)) atTop
        (𝓝 (Real.sqrt (-κ * t ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp (hrlim.mul_const _)
    have hval : Real.sqrt (-κ * t ^ 2) = Real.sqrt (-κ) * |t| := by
      rw [Real.sqrt_mul (by linarith), Real.sqrt_sq_eq_abs]
    rw [hval] at hsq
    refine Tendsto.congr' ?_ hsq
    filter_upwards [eventually_ge_atTop N] with n hn
    have hpos : 0 < 2 ^ n * θ n := by have := hθpos n hn; positivity
    have hid : r n * t ^ 2 = (2 ^ n * θ n) ^ 2 := by rw [hr]; field_simp
    rw [hid, Real.sqrt_sq (le_of_lt hpos)]
  have hconst : Tendsto (fun _ : ℕ => Hf t) atTop
      (𝓝 (Real.cos (Real.sqrt (-κ) * |t|))) := by
    have hcos := (Real.continuous_cos.tendsto _).comp hexp
    refine Tendsto.congr' ?_ hcos
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hrep n hn).symm
  have huniq := tendsto_nhds_unique hconst tendsto_const_nhds
  rw [← huniq, show Real.sqrt (-κ) * |t| = |Real.sqrt (-κ) * t| by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)], Real.cos_abs]

theorem chebyshev_forces_cosh_of_nonneg
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1)
    {κ : ℝ} (hκ : HasLogCurvature Hf κ) (hnn : 0 ≤ κ) :
    ∀ t : ℝ, t ≠ 0 → Hf t = Real.cosh (Real.sqrt κ * t) := by
  intro t ht
  rcases chebyshev_dyadic_dichotomy Hf hdbl t with hA | ⟨N, hB⟩
  · exact (chebyshev_cosh_branch Hf hdbl hκ t ht 0 (fun n _ => hA n)).2
  · obtain ⟨hle, hval⟩ := chebyshev_cos_branch Hf hdbl hκ t ht N hB
    have hκ0 : κ = 0 := le_antisymm hle hnn
    rw [hval, hκ0]
    simp

theorem chebyshev_forces_cos_of_nonpos
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1)
    {κ : ℝ} (hκ : HasLogCurvature Hf κ) (hnp : κ ≤ 0) :
    ∀ t : ℝ, t ≠ 0 → Hf t = Real.cos (Real.sqrt (-κ) * t) := by
  intro t ht
  rcases chebyshev_dyadic_dichotomy Hf hdbl t with hA | ⟨N, hB⟩
  · obtain ⟨hge, hval⟩ := chebyshev_cosh_branch Hf hdbl hκ t ht 0 (fun n _ => hA n)
    have hκ0 : κ = 0 := le_antisymm hnp hge
    rw [hval, hκ0]
    simp
  · exact (chebyshev_cos_branch Hf hdbl hκ t ht N hB).2

theorem chebyshev_zero_germ_forces_one
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1)
    (hκ : HasLogCurvature Hf 0) :
    ∀ t : ℝ, t ≠ 0 → Hf t = 1 := by
  intro t ht
  have h := chebyshev_forces_cosh_of_nonneg Hf hdbl hκ le_rfl t ht
  simpa using h

theorem chebyshev_logCurvature_one_forces_cosh
    (hdbl : ∀ s : ℝ, Hf (2 * s) = 2 * Hf s ^ 2 - 1)
    (hκ : HasLogCurvature Hf 1) :
    ∀ t : ℝ, t ≠ 0 → Hf t = Real.cosh t := by
  intro t ht
  have h := chebyshev_forces_cosh_of_nonneg Hf hdbl hκ zero_le_one t ht
  rwa [Real.sqrt_one, one_mul] at h

noncomputable def dentedCosh : ℝ → ℝ := fun t => if t = 0 then -(1/2) else Real.cosh t

theorem dentedCosh_doubling : ∀ s : ℝ, dentedCosh (2 * s) = 2 * dentedCosh s ^ 2 - 1 := by
  intro s
  rcases eq_or_ne s 0 with rfl | hs
  · norm_num [dentedCosh]
  · have h2s : (2 : ℝ) * s ≠ 0 := by positivity
    simp only [dentedCosh, if_neg hs, if_neg h2s]
    rw [Real.cosh_two_mul]
    nlinarith [Real.cosh_sq_sub_sinh_sq s]

theorem dentedCosh_hasLogCurvature_one : HasLogCurvature dentedCosh 1 := by
  refine Tendsto.congr' ?_ cosh_hasLogCurvature_one
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htne : t ≠ 0 := ht
  simp [dentedCosh, if_neg htne]

theorem dentedCosh_zero : dentedCosh 0 = -(1/2) := by norm_num [dentedCosh]

theorem dentedCosh_not_dAlembert :
    ¬ (∀ t u, dentedCosh (t + u) + dentedCosh (t - u)
        = 2 * dentedCosh t * dentedCosh u) := by
  intro h
  have h0 := h 0 0
  rw [add_zero, sub_zero, dentedCosh_zero] at h0
  norm_num at h0

theorem dAlembert_logCurvature_one_forces_cosh
    (hdA : ∀ t u, Hf (t + u) + Hf (t - u) = 2 * Hf t * Hf u)
    (hκ : HasLogCurvature Hf 1) :
    ∀ t : ℝ, Hf t = Real.cosh t := by
  have h0 : Hf 0 = 1 := dAlembert_zero_of_logCurvature Hf hdA hκ
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h0
  exact chebyshev_logCurvature_one_forces_cosh Hf (dAlembert_doubling Hf hdA h0) hκ t ht

theorem dAlembert_logCurvature_nonneg_forces_cosh {κ : ℝ} (hnn : 0 ≤ κ)
    (hdA : ∀ t u, Hf (t + u) + Hf (t - u) = 2 * Hf t * Hf u)
    (hκ : HasLogCurvature Hf κ) :
    ∀ t : ℝ, Hf t = Real.cosh (Real.sqrt κ * t) := by
  have h0 : Hf 0 = 1 := dAlembert_zero_of_germ Hf hdA hκ
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h0
  exact chebyshev_forces_cosh_of_nonneg Hf (dAlembert_doubling Hf hdA h0) hκ hnn t ht

theorem dAlembert_logCurvature_nonpos_forces_cos {κ : ℝ} (hnp : κ ≤ 0)
    (hdA : ∀ t u, Hf (t + u) + Hf (t - u) = 2 * Hf t * Hf u)
    (hκ : HasLogCurvature Hf κ) :
    ∀ t : ℝ, Hf t = Real.cos (Real.sqrt (-κ) * t) := by
  have h0 : Hf 0 = 1 := dAlembert_zero_of_germ Hf hdA hκ
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h0
  exact chebyshev_forces_cos_of_nonpos Hf (dAlembert_doubling Hf hdA h0) hκ hnp t ht

theorem dAlembert_logCurvature_pos_forces_cosh (κ : ℝ) (hκpos : 0 < κ)
    (hdA : ∀ t u, Hf (t + u) + Hf (t - u) = 2 * Hf t * Hf u)
    (hκ : HasLogCurvature Hf κ) :
    ∀ t : ℝ, Hf t = Real.cosh (Real.sqrt κ * t) :=
  dAlembert_logCurvature_nonneg_forces_cosh Hf (le_of_lt hκpos) hdA hκ

def CompositionUnitSlice (F : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → F x + F x = 2 * F x * F 1 + 2 * F x + 2 * F 1

def CompositionSquareSlice (F : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → F (x * x) + F 1 = 2 * F x * F x + 2 * F x + 2 * F x

theorem compositionUnitSlice_of_law {F : ℝ → ℝ} (hComp : SatisfiesCompositionLaw F) :
    CompositionUnitSlice F := by
  intro x hx
  have h := hComp x 1 hx one_pos
  rw [mul_one, div_one] at h
  linarith

theorem compositionSquareSlice_of_law {F : ℝ → ℝ} (hComp : SatisfiesCompositionLaw F) :
    CompositionSquareSlice F := by
  intro x hx
  have h := hComp x x hx hx
  rw [div_self (ne_of_gt hx)] at h
  linarith

theorem compositionSlices_logCurvature_forces_jcost
    (F : ℝ → ℝ)
    (h1 : CompositionUnitSlice F)
    (hsq : CompositionSquareSlice F)
    (hκ : HasLogCurvature (H F) 1) :
    ∀ x : ℝ, 0 < x → F x = Cost.Jcost x := by
  have hbranch : ∀ x : ℝ, 0 < x → F 1 * (F x + 1) = 0 := by
    intro x hx
    have h := h1 x hx
    nlinarith [h]
  have hone : F 1 = 0 := by
    by_contra hne
    have hconst : ∀ x : ℝ, 0 < x → F x = -1 := by
      intro x hx
      rcases mul_eq_zero.mp (hbranch x hx) with h | h
      · exact absurd h hne
      · linarith
    exact not_logCurvature_of_zero (H F)
      (fun t => by simp [H, G, hconst (Real.exp t) (Real.exp_pos t)]) 1 hκ
  have hH0 : H F 0 = 1 := by simp [H, G, hone]
  have hdbl : ∀ t : ℝ, H F (2 * t) = 2 * H F t ^ 2 - 1 := by
    intro t
    have hx : (0 : ℝ) < Real.exp t := Real.exp_pos t
    have h := hsq (Real.exp t) hx
    rw [hone, ← Real.exp_add] at h
    have hexp : Real.exp (t + t) = Real.exp (2 * t) := by rw [show t + t = 2 * t by ring]
    rw [hexp] at h
    simp only [H, G]
    nlinarith [h]
  intro x hx
  have hcosh : H F (Real.log x) = Real.cosh (Real.log x) := by
    rcases eq_or_ne (Real.log x) 0 with hl | hl
    · rw [hl, hH0, Real.cosh_zero]
    · exact chebyshev_logCurvature_one_forces_cosh (H F) hdbl hκ _ hl
  have ht : Real.exp (Real.log x) = x := Real.exp_log hx
  have hGc : G F (Real.log x) = Real.cosh (Real.log x) - 1 := by
    simp only [H] at hcosh
    linarith
  have hJG : G Cost.Jcost (Real.log x) = Real.cosh (Real.log x) - 1 :=
    Jcost_G_eq_cosh_sub_one (Real.log x)
  calc
    F x = F (Real.exp (Real.log x)) := by rw [ht]
    _ = G F (Real.log x) := rfl
    _ = Real.cosh (Real.log x) - 1 := hGc
    _ = G Cost.Jcost (Real.log x) := by simp only [hJG]
    _ = Cost.Jcost (Real.exp (Real.log x)) := by simp [G]
    _ = Cost.Jcost x := by simp [ht]

theorem compositionSquareSlice_logCurvature_forces_jcost
    (F : ℝ → ℝ)
    (hsq : CompositionSquareSlice F)
    (hκ : HasLogCurvature (H F) 1) :
    ∀ x : ℝ, 0 < x → F x = Cost.Jcost x := by
  have hmenu : F 1 * (F 1 + 1) = 0 := by
    have h := hsq 1 one_pos
    rw [mul_one] at h
    nlinarith [h]
  have hone : F 1 = 0 := by
    by_contra hne

    have hminus : F 1 = -1 := by
      rcases mul_eq_zero.mp hmenu with h | h
      · exact absurd h hne
      · linarith
    have hdbl0 : ∀ s : ℝ, H F (2 * s) = 2 * H F s ^ 2 := by
      intro s
      have hx : (0 : ℝ) < Real.exp s := Real.exp_pos s
      have h := hsq (Real.exp s) hx
      rw [hminus, ← Real.exp_add, show s + s = 2 * s by ring] at h
      simp only [H, G]
      nlinarith [h]
    have hstep : ∀ n : ℕ, 2 * H F (1 / 2 ^ (n + 1)) ^ 2 = H F (1 / 2 ^ n) := by
      intro n
      have h := hdbl0 (1 / 2 ^ (n + 1))
      rw [show 2 * (1 / 2 ^ (n + 1) : ℝ) = 1 / 2 ^ n by
        rw [pow_succ]; field_simp] at h
      exact h.symm
    have hs : Tendsto (fun n : ℕ => H F (1 / 2 ^ n)) atTop (𝓝 1) :=
      tendsto_samples_one (H F) hκ 1 one_ne_zero
    have hshift : Tendsto (fun n : ℕ => H F (1 / 2 ^ (n + 1))) atTop (𝓝 1) :=
      hs.comp (Filter.tendsto_add_atTop_nat 1)
    have htwo : Tendsto (fun n : ℕ => 2 * H F (1 / 2 ^ (n + 1)) ^ 2) atTop (𝓝 2) := by
      have h := (hshift.pow 2).const_mul (2 : ℝ)
      simpa using h
    have : (2 : ℝ) = 1 := tendsto_nhds_unique (htwo.congr hstep) hs
    norm_num at this
  have h1 : CompositionUnitSlice F := by
    intro x hx
    rw [hone]
    ring
  exact compositionSlices_logCurvature_forces_jcost F h1 hsq hκ

theorem dAlembert_of_compositionLaw (F : ℝ → ℝ) (hComp : SatisfiesCompositionLaw F) :
    ∀ t u, H F (t + u) + H F (t - u) = 2 * H F t * H F u := by
  have hCosh : CoshAddIdentity F := (composition_law_equiv_coshAdd F).mp hComp
  intro t u
  have hG := hCosh t u
  have hgoal :
      (G F (t + u) + 1) + (G F (t - u) + 1) = 2 * (G F t + 1) * (G F u + 1) := by
    calc
      (G F (t + u) + 1) + (G F (t - u) + 1)
          = (G F (t + u) + G F (t - u)) + 2 := by ring
      _ = (2 * (G F t * G F u) + 2 * (G F t + G F u)) + 2 := by rw [hG]
      _ = 2 * (G F t + 1) * (G F u + 1) := by ring
  simpa [H] using hgoal

theorem compositionLaw_logCurvature_forces_jcost
    (F : ℝ → ℝ)
    (hComp : SatisfiesCompositionLaw F)
    (hκ : HasLogCurvature (H F) 1) :
    ∀ x : ℝ, 0 < x → F x = Cost.Jcost x := by
  have hdA := dAlembert_of_compositionLaw F hComp
  have hcosh : ∀ t, H F t = Real.cosh t :=
    dAlembert_logCurvature_one_forces_cosh (H F) hdA hκ
  intro x hx
  have ht : Real.exp (Real.log x) = x := Real.exp_log hx
  have hGc : G F (Real.log x) = Real.cosh (Real.log x) - 1 := by
    have h := hcosh (Real.log x)
    simp only [H] at h
    linarith
  have hJG : G Cost.Jcost (Real.log x) = Real.cosh (Real.log x) - 1 :=
    Jcost_G_eq_cosh_sub_one (Real.log x)
  calc
    F x = F (Real.exp (Real.log x)) := by rw [ht]
    _ = G F (Real.log x) := rfl
    _ = Real.cosh (Real.log x) - 1 := hGc
    _ = G Cost.Jcost (Real.log x) := by simp only [hJG]
    _ = Cost.Jcost (Real.exp (Real.log x)) := by simp [G]
    _ = Cost.Jcost x := by simp [ht]

theorem compositionLaw_logCurvature_pos_forces_jcost_rpow
    (F : ℝ → ℝ) (κ : ℝ) (hκpos : 0 < κ)
    (hComp : SatisfiesCompositionLaw F)
    (hκ : HasLogCurvature (H F) κ) :
    ∀ x : ℝ, 0 < x → F x = Cost.Jcost (x ^ Real.sqrt κ) := by
  have hdA := dAlembert_of_compositionLaw F hComp
  have hcosh : ∀ t, H F t = Real.cosh (Real.sqrt κ * t) :=
    dAlembert_logCurvature_pos_forces_cosh (H F) κ hκpos hdA hκ
  intro x hx
  have hxr : (0 : ℝ) < x ^ Real.sqrt κ := Real.rpow_pos_of_pos hx _
  have hlogr : Real.log (x ^ Real.sqrt κ) = Real.sqrt κ * Real.log x :=
    Real.log_rpow hx _
  have hJ : Cost.Jcost (x ^ Real.sqrt κ) = Real.cosh (Real.sqrt κ * Real.log x) - 1 := by
    have h := Jcost_G_eq_cosh_sub_one (Real.log (x ^ Real.sqrt κ))
    simp only [G] at h
    rw [Real.exp_log hxr] at h
    rw [h, hlogr]
  have hF : F x = Real.cosh (Real.sqrt κ * Real.log x) - 1 := by
    have h := hcosh (Real.log x)
    simp only [H, G, Real.exp_log hx] at h
    linarith
  rw [hF, hJ]

theorem compositionLaw_logCurvature_forces_normalized
    (F : ℝ → ℝ)
    (hComp : SatisfiesCompositionLaw F)
    (hκ : HasLogCurvature (H F) 1) :
    IsNormalized F := by
  have h := dAlembert_zero_of_logCurvature (H F) (dAlembert_of_compositionLaw F hComp) hκ
  simpa [H, G] using h

theorem compositionLaw_logCurvature_forces_nonneg
    (F : ℝ → ℝ)
    (hComp : SatisfiesCompositionLaw F)
    (hκ : HasLogCurvature (H F) 1) :
    ∀ x : ℝ, 0 < x → 0 ≤ F x := by
  intro x hx
  rw [compositionLaw_logCurvature_forces_jcost F hComp hκ x hx]
  have := Cost.Jcost_nonneg hx
  simpa using this

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def HasGermAssignment (Hm : V → ℝ) (Q : V → ℝ) : Prop :=
  ∀ w : V, w ≠ 0 → HasLogCurvature (fun t : ℝ => Hm (t • w)) (Q w)

theorem cosh_inj_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : Real.cosh a = Real.cosh b) : a = b := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h
      (ne_of_lt (Real.cosh_lt_cosh.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb])))
  · exact heq
  · exact absurd h.symm
      (ne_of_lt (Real.cosh_lt_cosh.mpr (by rwa [abs_of_nonneg ha, abs_of_nonneg hb])))

theorem cosh_scaled_hasLogCurvature (k : ℝ) :
    HasLogCurvature (fun t : ℝ => Real.cosh (k * t)) (k ^ 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hfun : (fun t : ℝ => 2 * (Real.cosh (0 * t) - 1) / t ^ 2)
        = fun _ : ℝ => (0 : ℝ) := by
      funext t; norm_num
    show Tendsto _ _ _
    rw [hfun]
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)))
  · have hmul : Tendsto (fun t : ℝ => k * t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h : Tendsto (fun t : ℝ => k * t) (𝓝 (0 : ℝ)) (𝓝 (k * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero hk ht
    have hcomp := cosh_hasLogCurvature_one.comp hmul
    have hscaled := hcomp.mul_const (k ^ 2)
    rw [one_mul] at hscaled
    refine Tendsto.congr' ?_ hscaled
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ht
    show 2 * (Real.cosh (k * t) - 1) / (k * t) ^ 2 * k ^ 2
        = 2 * (Real.cosh (k * t) - 1) / t ^ 2
    rw [mul_pow]
    field_simp

theorem value_on_line (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (w : V) (hw0 : w ≠ 0) (hw : 0 < Q w) (t : ℝ) :
    Hm (t • w) = Real.cosh (Real.sqrt (Q w) * t) := by
  have hres : ∀ a b : ℝ,
      Hm ((a + b) • w) + Hm ((a - b) • w) = 2 * Hm (a • w) * Hm (b • w) := by
    intro a b
    have h := hdA (a • w) (b • w)
    rw [← add_smul, ← sub_smul] at h
    exact h
  exact dAlembert_logCurvature_pos_forces_cosh (fun t : ℝ => Hm (t • w)) (Q w) hw hres
    (hgerm w hw0) t

theorem germ_smul (Hm : V → ℝ) (Q : V → ℝ)
    (hgerm : HasGermAssignment Hm Q)
    (w : V) (hw0 : w ≠ 0) (s : ℝ) (hs : s ≠ 0) :
    Q (s • w) = s ^ 2 * Q w := by
  have hsw0 : s • w ≠ 0 := smul_ne_zero hs hw0

  have hmap : Tendsto (fun t : ℝ => t * s) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have h : Tendsto (fun t : ℝ => t * s) (𝓝 (0 : ℝ)) (𝓝 (0 * s)) :=
        (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_ne_zero ht hs
  have hcomp := (hgerm w hw0).comp hmap
  have hscaled : Tendsto
      (fun t : ℝ => 2 * (Hm ((t * s) • w) - 1) / (t * s) ^ 2 * s ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Q w * s ^ 2)) := hcomp.mul_const _
  have hgoal : HasLogCurvature (fun t : ℝ => Hm (t • (s • w))) (s ^ 2 * Q w) := by
    have hval : Q w * s ^ 2 = s ^ 2 * Q w := by ring
    rw [hval] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    rw [smul_smul]
    field_simp
  exact tendsto_nhds_unique (hgerm _ hsw0) hgoal

theorem dAlembert_zero_value_of_pos_germ (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x : V) (hx0 : x ≠ 0) (hQx : 0 < Q x) : Hm 0 = 1 := by
  have h := value_on_line Hm Q hdA hgerm x hx0 hQx 0
  simpa using h

theorem dAlembert_prod (Hm : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (h0 : Hm 0 = 1) (a b : V) :
    Hm (a + b) * Hm (a - b) = Hm a ^ 2 + Hm b ^ 2 - 1 := by
  have hA : Hm (a + a) = 2 * Hm a ^ 2 - 1 := by
    have h := hdA a a
    rw [sub_self, h0] at h
    nlinarith [h]
  have hB : Hm (b + b) = 2 * Hm b ^ 2 - 1 := by
    have h := hdA b b
    rw [sub_self, h0] at h
    nlinarith [h]
  have h := hdA (a + b) (a - b)
  have e1 : a + b + (a - b) = a + a := by abel
  have e2 : a + b - (a - b) = b + b := by abel
  rw [e1, e2, hA, hB] at h
  nlinarith [h]

theorem dAlembert_sq_diff (Hm : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (h0 : Hm 0 = 1) (a b : V) :
    (Hm (a + b) - Hm (a - b)) ^ 2 = 4 * (Hm a ^ 2 - 1) * (Hm b ^ 2 - 1) := by
  have hsum := hdA a b
  have hprod := dAlembert_prod Hm hdA h0 a b
  linear_combination (Hm (a + b) + Hm (a - b) + 2 * Hm a * Hm b) * hsum - 4 * hprod

theorem germ_zero_value (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (w : V) (hw : w ≠ 0) : Hm 0 = 1 := by
  have hline : ∀ t u : ℝ,
      Hm ((t + u) • w) + Hm ((t - u) • w) = 2 * Hm (t • w) * Hm (u • w) := by
    intro t u
    rw [add_smul, sub_smul]
    exact hdA (t • w) (u • w)
  have h := dAlembert_zero_of_germ (fun t : ℝ => Hm (t • w)) hline (hgerm w hw)
  simpa using h

theorem germ_parallelogram (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x + y ≠ 0) (hd : x - y ≠ 0) :
    Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y := by
  have gs := hgerm _ hs
  have gd := hgerm _ hd
  have gx := hgerm _ hx
  have gy := hgerm _ hy
  have hL : Tendsto
      (fun t : ℝ => 2 * (Hm (t • (x + y)) - 1) / t ^ 2
        + 2 * (Hm (t • (x - y)) - 1) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (Q (x + y) + Q (x - y))) := gs.add gd
  have ht2 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_pow 2).tendsto (0 : ℝ)
    exact h.mono_left nhdsWithin_le_nhds
  have hR : Tendsto
      (fun t : ℝ => (2 * (Hm (t • x) - 1) / t ^ 2) * (2 * (Hm (t • y) - 1) / t ^ 2)
          * t ^ 2
        + (2 * (2 * (Hm (t • x) - 1) / t ^ 2)
        + 2 * (2 * (Hm (t • y) - 1) / t ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (Q x * Q y * 0 + (2 * Q x + 2 * Q y))) :=
    ((gx.mul gy).mul ht2).add ((gx.const_mul 2).add (gy.const_mul 2))
  have hcongr : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      (2 * (Hm (t • x) - 1) / t ^ 2) * (2 * (Hm (t • y) - 1) / t ^ 2) * t ^ 2
        + (2 * (2 * (Hm (t • x) - 1) / t ^ 2)
        + 2 * (2 * (Hm (t • y) - 1) / t ^ 2))
      = 2 * (Hm (t • (x + y)) - 1) / t ^ 2 + 2 * (Hm (t • (x - y)) - 1) / t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hdal := hdA (t • x) (t • y)
    rw [← smul_add, ← smul_sub] at hdal
    field_simp
    nlinarith [hdal]
  have := tendsto_nhds_unique (hR.congr' hcongr) hL
  linarith [this]

theorem germ_polarization_sq (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x + y ≠ 0) (hd : x - y ≠ 0) :
    (Q (x + y) - Q (x - y)) ^ 2 = 16 * (Q x * Q y) := by
  have gs := hgerm _ hs
  have gd := hgerm _ hd
  have hp : Tendsto
      (fun t : ℝ => (Hm (t • (x + y)) - Hm (t • (x - y))) / t ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((Q (x + y) - Q (x - y)) / 2)) := by
    have h := (gs.sub gd).div_const 2
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    field_simp
    ring
  have hr : ∀ w : V, w ≠ 0 → Tendsto
      (fun t : ℝ => (Hm (t • w) ^ 2 - 1) / t ^ 2) (𝓝[≠] (0 : ℝ)) (𝓝 (Q w)) := by
    intro w hw
    have hg := hgerm w hw
    have hone : Tendsto (fun t : ℝ => Hm (t • w)) (𝓝[≠] (0 : ℝ)) (𝓝 1) :=
      tendsto_one_of_hasLogCurvature (fun t : ℝ => Hm (t • w)) hg
    have hmul := hg.mul (hone.add (tendsto_const_nhds (x := (1 : ℝ))
      (f := 𝓝[≠] (0 : ℝ))))
    have hval : Q w * (1 + 1) / 2 = Q w := by ring
    have h := hmul.div_const 2
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    field_simp
    ring
  have hprod := (hr x hx).mul (hr y hy)
  have h0 : Hm 0 = 1 := germ_zero_value Hm Q hdA hgerm x hx
  have hid : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      4 * ((Hm (t • x) ^ 2 - 1) / t ^ 2 * ((Hm (t • y) ^ 2 - 1) / t ^ 2))
        = ((Hm (t • (x + y)) - Hm (t • (x - y))) / t ^ 2) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have hkey := dAlembert_sq_diff Hm hdA h0 (t • x) (t • y)
    rw [← smul_add, ← smul_sub] at hkey
    field_simp
    nlinarith [hkey]
  have hlim := tendsto_nhds_unique (hp.pow 2) ((hprod.const_mul 4).congr' hid)
  nlinarith [hlim]

theorem germ_mul_nonneg (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x y : V) (hx : x ≠ 0) (hy : y ≠ 0) (hs : x + y ≠ 0) (hd : x - y ≠ 0) :
    0 ≤ Q x * Q y := by
  have h := germ_polarization_sq Hm Q hdA hgerm x y hx hy hs hd
  nlinarith [sq_nonneg (Q (x + y) - Q (x - y))]

open scoped Classical in

noncomputable def germExt (Q : V → ℝ) : V → ℝ := fun w => if w = 0 then 0 else Q w

theorem germExt_zero (Q : V → ℝ) : germExt Q (0 : V) = 0 := by
  simp [germExt]

theorem germExt_of_ne (Q : V → ℝ) {w : V} (hw : w ≠ 0) : germExt Q w = Q w := by
  simp [germExt, hw]

theorem germExt_smul (Hm : V → ℝ) (Q : V → ℝ)
    (hgerm : HasGermAssignment Hm Q) (s : ℝ) (w : V) :
    germExt Q (s • w) = s ^ 2 * germExt Q w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [germExt]
  rcases eq_or_ne s 0 with rfl | hs
  · simp [germExt]
  · rw [germExt_of_ne _ (smul_ne_zero hs hw), germExt_of_ne _ hw]
    exact germ_smul Hm Q hgerm w hw s hs

theorem germExt_neg (Hm : V → ℝ) (Q : V → ℝ)
    (hgerm : HasGermAssignment Hm Q) (w : V) :
    germExt Q (-w) = germExt Q w := by
  have h := germExt_smul Hm Q hgerm (-1 : ℝ) w
  rw [neg_one_smul] at h
  rw [h]; ring

theorem germExt_two (Hm : V → ℝ) (Q : V → ℝ)
    (hgerm : HasGermAssignment Hm Q) (w : V) :
    germExt Q (w + w) = 4 * germExt Q w := by
  have h := germExt_smul Hm Q hgerm (2 : ℝ) w
  rw [two_smul] at h
  rw [h]; ring

theorem germExt_parallelogram (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) (x y : V) :
    germExt Q (x + y) + germExt Q (x - y) = 2 * germExt Q x + 2 * germExt Q y := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add, zero_sub, germExt_zero, germExt_neg Hm Q hgerm y]; ring
  rcases eq_or_ne y 0 with rfl | hy
  · rw [add_zero, sub_zero, germExt_zero]; ring
  rcases eq_or_ne (x + y) 0 with hs | hs
  · have hy' : y = -x := by linear_combination (norm := module) hs
    subst hy'
    rw [show x + -x = (0 : V) by abel, show x - -x = x + x by abel,
      germExt_zero, germExt_two Hm Q hgerm x, germExt_neg Hm Q hgerm x]
    ring
  rcases eq_or_ne (x - y) 0 with hd | hd
  · have hy' : y = x := by linear_combination (norm := module) -hd
    subst hy'
    rw [show y - y = (0 : V) by abel, germExt_zero, germExt_two Hm Q hgerm y]
    ring
  · rw [germExt_of_ne _ hs, germExt_of_ne _ hd, germExt_of_ne _ hx, germExt_of_ne _ hy]
    exact germ_parallelogram Hm Q hdA hgerm x y hx hy hs hd

theorem germExt_polarization_sq (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) (x y : V) :
    (germExt Q (x + y) - germExt Q (x - y)) ^ 2
      = 16 * (germExt Q x * germExt Q y) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add, zero_sub, germExt_zero, germExt_neg Hm Q hgerm y]; ring
  rcases eq_or_ne y 0 with rfl | hy
  · rw [add_zero, sub_zero, germExt_zero]; ring
  rcases eq_or_ne (x + y) 0 with hs | hs
  · have hy' : y = -x := by linear_combination (norm := module) hs
    subst hy'
    rw [show x + -x = (0 : V) by abel, show x - -x = x + x by abel,
      germExt_zero, germExt_two Hm Q hgerm x, germExt_neg Hm Q hgerm x]
    ring
  rcases eq_or_ne (x - y) 0 with hd | hd
  · have hy' : y = x := by linear_combination (norm := module) -hd
    subst hy'
    rw [show y - y = (0 : V) by abel, germExt_zero, germExt_two Hm Q hgerm y]
    ring
  · rw [germExt_of_ne _ hs, germExt_of_ne _ hd, germExt_of_ne _ hx, germExt_of_ne _ hy]
    exact germ_polarization_sq Hm Q hdA hgerm x y hx hy hs hd

noncomputable def germPolar (Q : V → ℝ) (x y : V) : ℝ :=
  (germExt Q (x + y) - germExt Q (x - y)) / 4

theorem germPolar_sq (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) (x y : V) :
    germPolar Q x y ^ 2 = germExt Q x * germExt Q y := by
  have h := germExt_polarization_sq Hm Q hdA hgerm x y
  simp only [germPolar]
  field_simp
  linarith [h]

theorem germPolar_neg_left (Hm : V → ℝ) (Q : V → ℝ)
    (hgerm : HasGermAssignment Hm Q) (x y : V) :
    germPolar Q (-x) y = - germPolar Q x y := by
  simp only [germPolar]
  rw [show -x + y = -(x - y) by abel, show -x - y = -(x + y) by abel,
    germExt_neg Hm Q hgerm (x - y), germExt_neg Hm Q hgerm (x + y)]
  ring

theorem germPolar_parallelogram_left (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) (x₁ x₂ y : V) :
    germPolar Q (x₁ + x₂) y + germPolar Q (x₁ - x₂) y = 2 * germPolar Q x₁ y := by
  have h1 := germExt_parallelogram Hm Q hdA hgerm (x₁ + y) x₂
  have h2 := germExt_parallelogram Hm Q hdA hgerm (x₁ - y) x₂
  rw [show x₁ + y + x₂ = x₁ + x₂ + y by abel,
    show x₁ + y - x₂ = x₁ - x₂ + y by abel] at h1
  rw [show x₁ - y + x₂ = x₁ + x₂ - y by abel,
    show x₁ - y - x₂ = x₁ - x₂ - y by abel] at h2
  simp only [germPolar]
  linarith [h1, h2]

theorem germPolar_add_left (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) (x₁ x₂ y : V) :
    germPolar Q (x₁ + x₂) y = germPolar Q x₁ y + germPolar Q x₂ y := by
  have h1 := germPolar_parallelogram_left Hm Q hdA hgerm x₁ x₂ y
  have h2 := germPolar_parallelogram_left Hm Q hdA hgerm x₂ x₁ y
  rw [show x₂ + x₁ = x₁ + x₂ by abel] at h2
  have hodd : germPolar Q (x₂ - x₁) y = - germPolar Q (x₁ - x₂) y := by
    rw [show x₂ - x₁ = -(x₁ - x₂) by abel, germPolar_neg_left Hm Q hgerm]
  rw [hodd] at h2
  linarith [h1, h2]

theorem germPolar_zero_left (Hm : V → ℝ) (Q : V → ℝ)
    (hgerm : HasGermAssignment Hm Q) (y : V) :
    germPolar Q 0 y = 0 := by
  simp only [germPolar]
  rw [zero_add, zero_sub, germExt_neg Hm Q hgerm y]
  ring

theorem germPolar_smul_left (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) (s : ℝ) (x y : V) :
    germPolar Q (s • x) y = s * germPolar Q x y := by
  have hsq : ∀ v : V, germPolar Q v y ^ 2 = germExt Q v * germExt Q y :=
    fun v => germPolar_sq Hm Q hdA hgerm v y
  have h1 : germPolar Q (s • x) y ^ 2 = s ^ 2 * germPolar Q x y ^ 2 := by
    rw [hsq, hsq, germExt_smul Hm Q hgerm]; ring
  have hfac : (germPolar Q (s • x) y - s * germPolar Q x y)
      * (germPolar Q (s • x) y + s * germPolar Q x y) = 0 := by nlinarith [h1]
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · have hneg : germPolar Q (s • x) y = -(s * germPolar Q x y) := by linarith
    have hadd : germPolar Q ((s + 1) • x) y
        = germPolar Q (s • x) y + germPolar Q x y := by
      rw [add_smul, one_smul]
      exact germPolar_add_left Hm Q hdA hgerm (s • x) x y
    have h2 : germPolar Q ((s + 1) • x) y ^ 2 = (s + 1) ^ 2 * germPolar Q x y ^ 2 := by
      rw [hsq, hsq, germExt_smul Hm Q hgerm]; ring
    rw [hadd, hneg] at h2
    have hsL2 : s * germPolar Q x y ^ 2 = 0 := by nlinarith [h2]
    have hkey : s * germPolar Q x y = 0 := by
      rcases mul_eq_zero.mp hsL2 with h' | h'
      · simp [h']
      · have hz : germPolar Q x y = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h'
        simp [hz]
    rw [hneg, hkey]; ring

theorem germ_classification (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) :
    (∀ w : V, w ≠ 0 → Q w = 0) ∨
      ∃ (ℓ : V →ₗ[ℝ] ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1)
        ∧ ∀ w : V, w ≠ 0 → Q w = σ * ℓ w ^ 2 := by
  by_cases hzero : ∀ w : V, w ≠ 0 → Q w = 0
  · exact Or.inl hzero
  push_neg at hzero
  obtain ⟨x₁, hx₁0, hQx₁⟩ := hzero
  have hc : germExt Q x₁ ≠ 0 := by rwa [germExt_of_ne _ hx₁0]
  set c := germExt Q x₁ with hcdef
  set a : ℝ := (Real.sqrt |c|)⁻¹ with hadef
  have habs : 0 < |c| := abs_pos.mpr hc
  have ha0 : a ≠ 0 := by
    rw [hadef]
    exact inv_ne_zero (Real.sqrt_ne_zero'.mpr habs)
  have hasq : a ^ 2 = |c|⁻¹ := by
    rw [hadef, inv_pow, Real.sq_sqrt habs.le]
  set x₀ : V := a • x₁ with hx₀def
  have hx₀0 : x₀ ≠ 0 := smul_ne_zero ha0 hx₁0
  have hPx₀ : germExt Q x₀ = c / |c| := by
    rw [hx₀def, germExt_smul Hm Q hgerm, hasq, ← hcdef]
    field_simp
  set σ : ℝ := c / |c| with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · right
      rw [hσdef, abs_of_neg hneg]
      field_simp
    · left
      rw [hσdef, abs_of_pos hpos]
      field_simp
  have hσsq : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  refine Or.inr ⟨⟨⟨fun w => germPolar Q w x₀, ?_⟩, ?_⟩, σ, hσ, ?_⟩
  · intro u v
    exact germPolar_add_left Hm Q hdA hgerm u v x₀
  · intro s u
    simpa [smul_eq_mul] using germPolar_smul_left Hm Q hdA hgerm s u x₀
  · intro w hw
    have h := germPolar_sq Hm Q hdA hgerm w x₀
    rw [hPx₀, germExt_of_ne _ hw] at h
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    linear_combination (-σ) * h - Q w * hσsq

theorem germExt_classification (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) :
    (∀ w : V, germExt Q w = 0) ∨
      ∃ (ℓ : V →ₗ[ℝ] ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1)
        ∧ ∀ w : V, germExt Q w = σ * ℓ w ^ 2 := by
  rcases germ_classification Hm Q hdA hgerm with hz | ⟨ℓ, σ, hσ, hQ⟩
  · refine Or.inl fun w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · exact germExt_zero Q
    · rw [germExt_of_ne _ hw]; exact hz w hw
  · refine Or.inr ⟨ℓ, σ, hσ, fun w => ?_⟩
    rcases eq_or_ne w 0 with rfl | hw
    · rw [germExt_zero, map_zero]; ring
    · rw [germExt_of_ne _ hw]; exact hQ w hw

theorem sq_one_le_of_pos_germ (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x : V) (hx0 : x ≠ 0) (hQx : 0 < Q x) (b : V) : 1 ≤ Hm b ^ 2 := by
  have h0 := dAlembert_zero_value_of_pos_germ Hm Q hdA hgerm x hx0 hQx
  have hxval : Hm x = Real.cosh (Real.sqrt (Q x)) := by
    have h := value_on_line Hm Q hdA hgerm x hx0 hQx 1
    simpa using h
  have hxgt : 1 < Hm x := by
    rw [hxval]; exact Real.one_lt_cosh.mpr (Real.sqrt_pos.mpr hQx).ne'
  have hsq := dAlembert_sq_diff Hm hdA h0 x b
  nlinarith [hsq, hxgt, sq_nonneg (Hm (x + b) - Hm (x - b)), sq_nonneg (Hm x - 1),
    sq_nonneg (Hm x + 1)]

theorem germ_nonneg_of_pos_somewhere (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x : V) (hx0 : x ≠ 0) (hQx : 0 < Q x) (v : V) (hv0 : v ≠ 0) : 0 ≤ Q v := by
  by_contra hcon
  push_neg at hcon
  have hg := hgerm v hv0
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Q v - 1 < 2 * (Hm (s • v) - 1) / s ^ 2 :=
    hg.eventually (eventually_gt_nhds (by linarith))
  have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 2 * (Hm (s • v) - 1) / s ^ 2 < 0 :=
    hg.eventually (eventually_lt_nhds hcon)
  have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (1 - Q v) * s ^ 2 < 4 := by
    have hlim : Tendsto (fun s : ℝ => (1 - Q v) * s ^ 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_const.mul (continuous_pow 2)).tendsto (0 : ℝ)
    exact (hlim.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 4))).filter_mono
      nhdsWithin_le_nhds
  have h4 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs using hs
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := (h1.and (h2.and (h3.and h4))).exists
  have hspos : 0 < s ^ 2 := by positivity
  have hlt1 : Hm (s • v) < 1 := by
    have := (div_lt_iff₀ hspos).mp hs2
    linarith [this]
  have hge : 1 ≤ Hm (s • v) ^ 2 := sq_one_le_of_pos_germ Hm Q hdA hgerm x hx0 hQx _
  have hle : Hm (s • v) ≤ -1 := by nlinarith [hge, hlt1]
  have hlow := (lt_div_iff₀ hspos).mp hs1
  nlinarith [hlow, hle, hs3, hspos]

theorem no_dAlembert_of_unit_pair (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x y : V) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hs0 : x + y ≠ 0) (hd0 : x - y ≠ 0)
    (hx : Q x = 1) (hy : Q y = 1)
    (hp : 0 < Q (x + y)) (hm : 0 < Q (x - y)) : False := by
  have hxpos : 0 < Q x := by rw [hx]; norm_num
  have hypos : 0 < Q y := by rw [hy]; norm_num
  set p := Real.sqrt (Q (x + y)) with hpdef
  set m := Real.sqrt (Q (x - y)) with hmdef
  have hp0 : 0 < p := Real.sqrt_pos.mpr hp
  have hm0 : 0 < m := Real.sqrt_pos.mpr hm
  have vx : ∀ t : ℝ, Hm (t • x) = Real.cosh t := by
    intro t; have h := value_on_line Hm Q hdA hgerm x hx0 hxpos t
    rw [hx, Real.sqrt_one, one_mul] at h; exact h
  have vy : ∀ t : ℝ, Hm (t • y) = Real.cosh t := by
    intro t; have h := value_on_line Hm Q hdA hgerm y hy0 hypos t
    rw [hy, Real.sqrt_one, one_mul] at h; exact h
  have key : ∀ t : ℝ, Real.cosh (p * t) + Real.cosh (m * t)
      = 2 * Real.cosh t * Real.cosh t := by
    intro t
    have h := hdA (t • x) (t • y)
    rw [← smul_add, ← smul_sub,
      value_on_line Hm Q hdA hgerm (x + y) hs0 hp t,
      value_on_line Hm Q hdA hgerm (x - y) hd0 hm t, vx, vy] at h
    exact h
  have k1 := key 1
  have k2 := key 2
  rw [mul_one, mul_one] at k1
  rw [show p * 2 = 2 * p from mul_comm _ _, show m * 2 = 2 * m from mul_comm _ _,
    Real.cosh_two_mul, Real.cosh_two_mul] at k2
  have hX : 1 < Real.cosh p := Real.one_lt_cosh.mpr hp0.ne'
  have hY : 1 < Real.cosh m := Real.one_lt_cosh.mpr hm0.ne'
  have hc2 : Real.cosh 2 = 2 * Real.cosh 1 ^ 2 - 1 := by
    have h := Real.cosh_two_mul 1
    have hpy := Real.cosh_sq_sub_sinh_sq 1
    rw [show (2 : ℝ) * 1 = 2 by norm_num] at h
    linarith [h, hpy]
  nlinarith [k1, k2, hc2, hX, hY,
    Real.cosh_sq_sub_sinh_sq p, Real.cosh_sq_sub_sinh_sq m,
    mul_pos (sub_pos.mpr hX) (sub_pos.mpr hY)]

theorem germ_null_direction_of_equal (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x y : V) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hs0 : x + y ≠ 0) (hd0 : x - y ≠ 0)
    (hxy : Q x = Q y) (hQx : 0 < Q x) :
    ¬ (0 < Q (x + y) ∧ 0 < Q (x - y)) := by
  rintro ⟨hp, hm⟩
  have hQy : 0 < Q y := hxy ▸ hQx
  set a := (Real.sqrt (Q x))⁻¹ with hadef
  have ha0 : 0 < a := by rw [hadef]; exact inv_pos.mpr (Real.sqrt_pos.mpr hQx)
  have hasq : a ^ 2 * Q x = 1 := by
    rw [hadef, inv_pow, Real.sq_sqrt hQx.le]
    exact inv_mul_cancel₀ hQx.ne'
  have hux : Q (a • x) = 1 := by
    rw [germ_smul Hm Q hgerm x hx0 a ha0.ne', hasq]
  have huy : Q (a • y) = 1 := by
    rw [germ_smul Hm Q hgerm y hy0 a ha0.ne', ← hxy, hasq]
  have hsp : 0 < Q (a • (x + y)) := by
    rw [germ_smul Hm Q hgerm (x + y) hs0 a ha0.ne']
    positivity
  have hsm : 0 < Q (a • (x - y)) := by
    rw [germ_smul Hm Q hgerm (x - y) hd0 a ha0.ne']
    positivity
  refine no_dAlembert_of_unit_pair Hm Q hdA hgerm (a • x) (a • y)
    (smul_ne_zero ha0.ne' hx0) (smul_ne_zero ha0.ne' hy0)
    (by rw [← smul_add]; exact smul_ne_zero ha0.ne' hs0)
    (by rw [← smul_sub]; exact smul_ne_zero ha0.ne' hd0)
    hux huy ?_ ?_
  · rw [← smul_add]; exact hsp
  · rw [← smul_sub]; exact hsm

theorem germ_null_direction_eq_zero (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x y : V) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hs0 : x + y ≠ 0) (hd0 : x - y ≠ 0)
    (hxy : Q x = Q y) (hQx : 0 < Q x) :
    Q (x + y) = 0 ∨ Q (x - y) = 0 := by
  have hp := germ_nonneg_of_pos_somewhere Hm Q hdA hgerm x hx0 hQx (x + y) hs0
  have hm := germ_nonneg_of_pos_somewhere Hm Q hdA hgerm x hx0 hQx (x - y) hd0
  have hnot := germ_null_direction_of_equal Hm Q hdA hgerm x y hx0 hy0 hs0 hd0 hxy hQx
  rcases eq_or_lt_of_le hp with h | h
  · exact Or.inl h.symm
  · rcases eq_or_lt_of_le hm with h' | h'
    · exact Or.inr h'.symm
    · exact absurd ⟨h, h'⟩ hnot

theorem value_on_null_line (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (w : V) (hw0 : w ≠ 0) (hQw : Q w = 0) : ∀ t : ℝ, Hm (t • w) = 1 := by
  have hfdA : ∀ a b : ℝ, Hm ((a + b) • w) + Hm ((a - b) • w)
      = 2 * Hm (a • w) * Hm (b • w) := by
    intro a b
    have h := hdA (a • w) (b • w)
    rw [← add_smul, ← sub_smul] at h
    exact h
  have hfκ : HasLogCurvature (fun t : ℝ => Hm (t • w)) 0 := by
    have h := hgerm w hw0; rwa [hQw] at h
  have hf0 : (fun t : ℝ => Hm (t • w)) 0 = 1 :=
    dAlembert_zero_of_germ (fun t : ℝ => Hm (t • w)) hfdA hfκ
  have hdbl : ∀ s : ℝ, Hm ((2 * s) • w) = 2 * Hm (s • w) ^ 2 - 1 :=
    dAlembert_doubling (fun t : ℝ => Hm (t • w)) hfdA hf0
  have hmain := chebyshev_zero_germ_forces_one (fun t : ℝ => Hm (t • w)) hdbl hfκ
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using hf0
  · exact hmain t ht

theorem germ_diagonals_of_unit_pair (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x y : V) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hs0 : x + y ≠ 0) (hd0 : x - y ≠ 0)
    (hx : Q x = 1) (hy : Q y = 1) :
    (Q (x + y) = 4 ∧ Q (x - y) = 0) ∨ (Q (x + y) = 0 ∧ Q (x - y) = 4) := by

  have hsum := germ_parallelogram Hm Q hdA hgerm x y hx0 hy0 hs0 hd0
  have hdiff := germ_polarization_sq Hm Q hdA hgerm x y hx0 hy0 hs0 hd0
  rw [hx, hy] at hsum hdiff
  have hpm : Q (x + y) - Q (x - y) = 4 ∨ Q (x + y) - Q (x - y) = -4 := by
    have h : (Q (x + y) - Q (x - y) - 4) * (Q (x + y) - Q (x - y) + 4) = 0 := by
      nlinarith [hdiff]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hpm with h | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem no_dAlembert_positive_definite_germ (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (hpos : ∀ w : V, w ≠ 0 → 0 < Q w)
    (x y : V) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hne : ∀ s : ℝ, y ≠ s • x) : False := by
  have hQx : 0 < Q x := hpos x hx0
  have hQy : 0 < Q y := hpos y hy0
  set a := (Real.sqrt (Q x))⁻¹ with hadef
  set b := (Real.sqrt (Q y))⁻¹ with hbdef
  have ha0 : 0 < a := by rw [hadef]; exact inv_pos.mpr (Real.sqrt_pos.mpr hQx)
  have hb0 : 0 < b := by rw [hbdef]; exact inv_pos.mpr (Real.sqrt_pos.mpr hQy)
  have hux : Q (a • x) = 1 := by
    rw [germ_smul Hm Q hgerm x hx0 a ha0.ne', hadef, inv_pow,
      Real.sq_sqrt hQx.le]
    exact inv_mul_cancel₀ hQx.ne'
  have huy : Q (b • y) = 1 := by
    rw [germ_smul Hm Q hgerm y hy0 b hb0.ne', hbdef, inv_pow,
      Real.sq_sqrt hQy.le]
    exact inv_mul_cancel₀ hQy.ne'
  have hsum : a • x + b • y ≠ 0 := by
    intro h
    have hby' : b • y = -(a • x) := by linear_combination (norm := module) h
    exact hne (-(a / b)) (by
      have hb : (b : ℝ) ≠ 0 := hb0.ne'
      have := congrArg (fun z : V => b⁻¹ • z) hby'
      simpa [smul_smul, inv_mul_cancel₀ hb, div_eq_mul_inv, mul_comm, mul_left_comm,
        mul_assoc, neg_smul] using this)
  have hdiff : a • x - b • y ≠ 0 := by
    intro h
    have hby' : b • y = a • x := by linear_combination (norm := module) -h
    exact hne (a / b) (by
      have hb : (b : ℝ) ≠ 0 := hb0.ne'
      have := congrArg (fun z : V => b⁻¹ • z) hby'
      simpa [smul_smul, inv_mul_cancel₀ hb, div_eq_mul_inv, mul_comm, mul_left_comm,
        mul_assoc] using this)
  exact no_dAlembert_of_unit_pair Hm Q hdA hgerm (a • x) (b • y)
    (smul_ne_zero ha0.ne' hx0) (smul_ne_zero hb0.ne' hy0) hsum hdiff hux huy
    (hpos _ hsum) (hpos _ hdiff)

theorem value_on_line_of_nonneg (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (w : V) (hw0 : w ≠ 0) (hw : 0 ≤ Q w) (t : ℝ) :
    Hm (t • w) = Real.cosh (Real.sqrt (Q w) * t) := by
  have hres : ∀ a b : ℝ,
      Hm ((a + b) • w) + Hm ((a - b) • w) = 2 * Hm (a • w) * Hm (b • w) := by
    intro a b
    have h := hdA (a • w) (b • w)
    rw [← add_smul, ← sub_smul] at h
    exact h
  exact dAlembert_logCurvature_nonneg_forces_cosh (fun t : ℝ => Hm (t • w)) hw hres
    (hgerm w hw0) t

theorem value_on_line_of_nonpos (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (w : V) (hw0 : w ≠ 0) (hw : Q w ≤ 0) (t : ℝ) :
    Hm (t • w) = Real.cos (Real.sqrt (-Q w) * t) := by
  have hres : ∀ a b : ℝ,
      Hm ((a + b) • w) + Hm ((a - b) • w) = 2 * Hm (a • w) * Hm (b • w) := by
    intro a b
    have h := hdA (a • w) (b • w)
    rw [← add_smul, ← sub_smul] at h
    exact h
  exact dAlembert_logCurvature_nonpos_forces_cos (fun t : ℝ => Hm (t • w)) hw hres
    (hgerm w hw0) t

theorem dAlembert_germ_value_classification (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) :
    (∀ w : V, w ≠ 0 → Hm w = 1)
      ∨ (∃ ℓ : V →ₗ[ℝ] ℝ, ∀ w : V, Hm w = Real.cosh (ℓ w))
      ∨ (∃ ℓ : V →ₗ[ℝ] ℝ, ∀ w : V, Hm w = Real.cos (ℓ w)) := by
  have hline : ∀ w : V, ∀ a b : ℝ,
      Hm ((a + b) • w) + Hm ((a - b) • w) = 2 * Hm (a • w) * Hm (b • w) := by
    intro w a b
    have h := hdA (a • w) (b • w)
    rw [← add_smul, ← sub_smul] at h
    exact h
  have hcoshabs : ∀ z : ℝ, Real.cosh |z| = Real.cosh z := by
    intro z
    rcases abs_choice z with h | h
    · rw [h]
    · rw [h, Real.cosh_neg]
  by_cases hV : ∀ v : V, v = 0
  · exact Or.inl (fun w hw => absurd (hV w) hw)
  push_neg at hV
  obtain ⟨v, hv⟩ := hV
  have h0 : Hm 0 = 1 := germ_zero_value Hm Q hdA hgerm v hv
  rcases germ_classification Hm Q hdA hgerm with hz | ⟨ℓ, σ, hσ, hQ⟩
  · exact Or.inl (fun w hw => by
      have h := value_on_null_line Hm Q hdA hgerm w hw (hz w hw) 1
      simpa using h)
  rcases hσ with rfl | rfl
  · refine Or.inr (Or.inl ⟨ℓ, ?_⟩)
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp [h0]
    have hQw : Q w = ℓ w ^ 2 := by rw [hQ w hw]; ring
    have hnn : 0 ≤ Q w := by rw [hQw]; positivity
    have h := dAlembert_logCurvature_nonneg_forces_cosh (fun t : ℝ => Hm (t • w))
      hnn (hline w) (hgerm w hw) 1
    rw [one_smul, mul_one, hQw, Real.sqrt_sq_eq_abs, hcoshabs] at h
    exact h
  · refine Or.inr (Or.inr ⟨ℓ, ?_⟩)
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simp [h0]
    have hQw : Q w = -(ℓ w ^ 2) := by rw [hQ w hw]; ring
    have hnp : Q w ≤ 0 := by rw [hQw]; simp; positivity
    have h := dAlembert_logCurvature_nonpos_forces_cos (fun t : ℝ => Hm (t • w))
      hnp (hline w) (hgerm w hw) 1
    rw [one_smul, mul_one, hQw, neg_neg, Real.sqrt_sq_eq_abs] at h
    rw [h, ← Real.cos_abs (ℓ w)]

theorem dAlembert_germ_dichotomy [Nontrivial V] (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q) :
    (∃ ℓ : V →ₗ[ℝ] ℝ, ∀ w : V, Hm w = Real.cosh (ℓ w))
      ∨ (∃ ℓ : V →ₗ[ℝ] ℝ, ∀ w : V, Hm w = Real.cos (ℓ w)) := by
  rcases dAlembert_germ_value_classification Hm Q hdA hgerm with hone | h | h
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine Or.inl ⟨0, ?_⟩
    intro w
    rcases eq_or_ne w 0 with rfl | hw
    · simpa using germ_zero_value Hm Q hdA hgerm v hv
    · simpa using hone w hw
  · exact Or.inl h
  · exact Or.inr h

theorem cosh_eq_cos_forces_one (f g : V → ℝ)
    (h : ∀ w : V, Real.cosh (f w) = Real.cos (g w)) (w : V) :
    Real.cosh (f w) = 1 := by
  have h1 : (1 : ℝ) ≤ Real.cosh (f w) := Real.one_le_cosh _
  have h2 : Real.cos (g w) ≤ 1 := Real.cos_le_one _
  linarith [h w]

theorem germ_diagonals_of_classification (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (x y : V) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hs0 : x + y ≠ 0) (hd0 : x - y ≠ 0)
    (hx : Q x = 1) (hy : Q y = 1) :
    (Q (x + y) = 4 ∧ Q (x - y) = 0) ∨ (Q (x + y) = 0 ∧ Q (x - y) = 4) := by
  rcases germ_classification Hm Q hdA hgerm with hz | ⟨ℓ, σ, hσ, hQ⟩
  · rw [hz x hx0] at hx; norm_num at hx
  have hσ1 : σ = 1 := by
    rcases hσ with h | h
    · exact h
    · have hxv := hQ x hx0
      rw [hx, h] at hxv
      nlinarith [sq_nonneg (ℓ x)]
  rw [hσ1] at hQ
  simp only [one_mul] at hQ
  have hex : ℓ x ^ 2 = 1 := by rw [← hQ x hx0, hx]
  have hey : ℓ y ^ 2 = 1 := by rw [← hQ y hy0, hy]
  have hps : Q (x + y) = (ℓ x + ℓ y) ^ 2 := by rw [hQ _ hs0, map_add]
  have hms : Q (x - y) = (ℓ x - ℓ y) ^ 2 := by rw [hQ _ hd0, map_sub]
  have hxc : ℓ x = 1 ∨ ℓ x = -1 := by
    rcases mul_eq_zero.mp (by nlinarith [hex] : (ℓ x - 1) * (ℓ x + 1) = 0) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hyc : ℓ y = 1 ∨ ℓ y = -1 := by
    rcases mul_eq_zero.mp (by nlinarith [hey] : (ℓ y - 1) * (ℓ y + 1) = 0) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hxc with h1 | h1 <;> rcases hyc with h2 | h2 <;>
    rw [hps, hms, h1, h2] <;> norm_num

theorem no_dAlembert_positive_definite_germ_of_classification (Hm : V → ℝ) (Q : V → ℝ)
    (hdA : ∀ u v : V, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm Q)
    (hpos : ∀ w : V, w ≠ 0 → 0 < Q w)
    (x y : V) (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hne : ∀ s : ℝ, y ≠ s • x) : False := by
  rcases germ_classification Hm Q hdA hgerm with hz | ⟨ℓ, σ, hσ, hQ⟩
  · exact absurd (hz x hx0) (hpos x hx0).ne'
  have hlx : ℓ x ≠ 0 := by
    intro h
    have hxv := hQ x hx0
    rw [h] at hxv
    simp at hxv
    exact absurd hxv (hpos x hx0).ne'
  have hw0 : ℓ y • x - ℓ x • y ≠ 0 := by
    intro h
    have hy' : ℓ x • y = ℓ y • x := by linear_combination (norm := module) -h
    refine hne (ℓ y / ℓ x) ?_
    have hcong := congrArg (fun z : V => (ℓ x)⁻¹ • z) hy'
    simpa [smul_smul, inv_mul_cancel₀ hlx, div_eq_mul_inv, mul_comm] using hcong
  have hlw : ℓ (ℓ y • x - ℓ x • y) = 0 := by
    simp only [map_sub, map_smul, smul_eq_mul]; ring
  have hQw := hQ _ hw0
  rw [hlw] at hQw
  simp at hQw
  exact absurd hQw (hpos _ hw0).ne'

noncomputable def planarShadow (w : ℝ × ℝ) : ℝ := Real.cosh w.1

def planarShadowGerm (w : ℝ × ℝ) : ℝ := w.1 ^ 2

theorem planarShadow_dAlembert : ∀ u v : ℝ × ℝ,
    planarShadow (u + v) + planarShadow (u - v)
      = 2 * planarShadow u * planarShadow v := by
  intro u v
  simp only [planarShadow, Prod.fst_add, Prod.fst_sub, Real.cosh_add, Real.cosh_sub]
  ring

theorem planarShadow_germAssignment :
    HasGermAssignment planarShadow planarShadowGerm := by
  intro w _
  have hfun : (fun t : ℝ => planarShadow (t • w))
      = fun t : ℝ => Real.cosh (w.1 * t) := by
    funext t
    simp only [planarShadow, Prod.smul_fst, smul_eq_mul, mul_comm t w.1]
  rw [hfun]
  exact cosh_scaled_hasLogCurvature w.1

theorem planarShadow_germ_not_definite :
    0 < planarShadowGerm ((1 : ℝ), (0 : ℝ)) ∧
      0 < planarShadowGerm ((1 : ℝ), (1 : ℝ)) ∧
      planarShadowGerm ((0 : ℝ), (1 : ℝ)) = 0 :=
  ⟨by norm_num [planarShadowGerm], by norm_num [planarShadowGerm],
    by norm_num [planarShadowGerm]⟩

theorem cos_scaled_hasLogCurvature (k : ℝ) :
    HasLogCurvature (fun t : ℝ => Real.cos (k * t)) (-(k ^ 2)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hfun : (fun t : ℝ => 2 * (Real.cos (0 * t) - 1) / t ^ 2)
        = fun _ : ℝ => (0 : ℝ) := by
      funext t; norm_num
    show Tendsto _ _ _
    rw [hfun]
    simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)))
  · have hmul : Tendsto (fun t : ℝ => k * t) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · have h : Tendsto (fun t : ℝ => k * t) (𝓝 (0 : ℝ)) (𝓝 (k * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero hk ht
    have hcomp := cos_hasLogCurvature_neg_one.comp hmul
    have hscaled := hcomp.mul_const (k ^ 2)
    rw [neg_one_mul] at hscaled
    refine Tendsto.congr' ?_ hscaled
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ht
    show 2 * (Real.cos (k * t) - 1) / (k * t) ^ 2 * k ^ 2
        = 2 * (Real.cos (k * t) - 1) / t ^ 2
    rw [mul_pow]
    field_simp

noncomputable def planarWave (w : ℝ × ℝ) : ℝ := Real.cos w.1

def planarWaveGerm (w : ℝ × ℝ) : ℝ := -(w.1 ^ 2)

theorem planarWave_dAlembert : ∀ u v : ℝ × ℝ,
    planarWave (u + v) + planarWave (u - v)
      = 2 * planarWave u * planarWave v := by
  intro u v
  simp only [planarWave, Prod.fst_add, Prod.fst_sub, Real.cos_add, Real.cos_sub]
  ring

theorem planarWave_germAssignment :
    HasGermAssignment planarWave planarWaveGerm := by
  intro w _
  have hfun : (fun t : ℝ => planarWave (t • w))
      = fun t : ℝ => Real.cos (w.1 * t) := by
    funext t
    simp only [planarWave, Prod.smul_fst, smul_eq_mul, mul_comm t w.1]
  rw [hfun]
  exact cos_scaled_hasLogCurvature w.1

def euclideanGerm (w : ℝ × ℝ) : ℝ := w.1 ^ 2 + w.2 ^ 2

theorem no_planar_euclidean_germ (Hm : ℝ × ℝ → ℝ)
    (hdA : ∀ u v : ℝ × ℝ, Hm (u + v) + Hm (u - v) = 2 * Hm u * Hm v)
    (hgerm : HasGermAssignment Hm euclideanGerm) : False := by
  refine no_dAlembert_of_unit_pair Hm euclideanGerm hdA hgerm ((1 : ℝ), (0 : ℝ))
    ((0 : ℝ), (1 : ℝ)) (by norm_num [Prod.ext_iff]) (by norm_num [Prod.ext_iff])
    (by norm_num [Prod.ext_iff]) (by norm_num [Prod.ext_iff])
    (by norm_num [euclideanGerm]) (by norm_num [euclideanGerm]) ?_ ?_
  · norm_num [euclideanGerm, Prod.mk_add_mk]
  · norm_num [euclideanGerm, Prod.mk_sub_mk]

end

end FunctionalEquation
end Cost
end RecognitionPhysics.Derivation
