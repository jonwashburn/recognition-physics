import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open Finset Polynomial Complex Filter Topology MeasureTheory

noncomputable section

theorem prod_range_sub_pow {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (x : ℂ) :
    ∏ k ∈ range N, (x - ζ ^ k) = x ^ N - 1 := by
  have himg : (range N).image (fun k => ζ ^ k) = nthRootsFinset N (1 : ℂ) := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
      rw [mem_nthRootsFinset hN, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · rw [hζ.card_nthRootsFinset, Finset.card_image_of_injOn, Finset.card_range]
      intro i hi j hj hij
      exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
  have hp := X_pow_sub_one_eq_prod hN hζ
  have he := congrArg (Polynomial.eval x) hp
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at he
  rw [he, ← himg, Finset.prod_image]
  intro i hi j hj hij
  exact hζ.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij

theorem pair_factor (lam θ : ℝ) :
    ((lam : ℂ) - Complex.exp (θ * I)) * ((lam : ℂ) - Complex.exp (-(θ * I))) =
      ((lam ^ 2 - 2 * lam * Real.cos θ + 1 : ℝ) : ℂ) := by
  rw [Complex.exp_mul_I, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  have h := Complex.sin_sq_add_cos_sq (θ : ℂ)
  linear_combination h + (-(Complex.sin (θ : ℂ)) ^ 2) * Complex.I_sq

theorem ring_product_lam (N : ℕ) (hN : 0 < N) (lam : ℝ) :
    ∏ k ∈ range N, (lam ^ 2 - 2 * lam * Real.cos (2 * Real.pi * k / N) + 1) = (lam ^ N - 1) ^ 2 := by
  have hζ := Complex.isPrimitiveRoot_exp N hN.ne'
  set ζ := Complex.exp (2 * Real.pi * I / N) with hζdef
  have h1 := prod_range_sub_pow hN hζ (lam : ℂ)
  have h2 := prod_range_sub_pow hN hζ.inv (lam : ℂ)
  have hk : ∀ k : ℕ, ((lam : ℂ) - ζ ^ k) * ((lam : ℂ) - ζ⁻¹ ^ k) =
      ((lam ^ 2 - 2 * lam * Real.cos (2 * Real.pi * k / N) + 1 : ℝ) : ℂ) := by
    intro k
    have e1 : ζ ^ k = Complex.exp (((2 * Real.pi * k / N : ℝ) : ℂ) * I) := by
      rw [hζdef, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have e2 : ζ⁻¹ ^ k = Complex.exp (-(((2 * Real.pi * k / N : ℝ) : ℂ) * I)) := by
      rw [inv_pow, e1, ← Complex.exp_neg]
    rw [e1, e2, pair_factor]
  apply Complex.ofReal_injective
  push_cast
  rw [show (((lam : ℂ) ^ N - 1) ^ 2) = (∏ k ∈ range N, ((lam : ℂ) - ζ ^ k)) * ∏ k ∈ range N, ((lam : ℂ) - ζ⁻¹ ^ k) by
    rw [h1, h2]; ring, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [hk k]
  push_cast
  ring

theorem ring_product (N : ℕ) (hN : 0 < N) (E : ℝ) :
    ∏ k ∈ range N, (2 * Real.cosh E - 2 * Real.cos (2 * Real.pi * k / N)) = 2 * Real.cosh (N * E) - 2 := by
  have h := ring_product_lam N hN (Real.exp E)
  have hl : 0 < Real.exp E := Real.exp_pos E
  have hfac : ∀ k : ℕ, Real.exp E ^ 2 - 2 * Real.exp E * Real.cos (2 * Real.pi * k / N) + 1 =
      Real.exp E * (2 * Real.cosh E - 2 * Real.cos (2 * Real.pi * k / N)) := by
    intro k
    rw [Real.cosh_eq, Real.exp_neg]
    field_simp
    ring
  simp only [hfac] at h
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h
  have hN' : Real.exp E ^ N ≠ 0 := pow_ne_zero _ hl.ne'
  have e : 2 * Real.cosh (N * E) - 2 = (Real.exp E ^ N - 1) ^ 2 / Real.exp E ^ N := by
    rw [Real.cosh_eq, ← Real.exp_nat_mul, Real.exp_neg]
    field_simp
    ring
  rw [e, ← h]
  field_simp

theorem time_mode_sum (m : ℝ) (hm : 0 < m) : ∫ y : ℝ, Real.exp (-(m / 2) * y ^ 2) = Real.sqrt (2 * Real.pi / m) := by
  rw [integral_gaussian]
  congr 1
  field_simp

theorem mode_values_pos (N : ℕ) (E : ℝ) (hE : 0 < E) (k : ℕ) : 0 < 2 * Real.cosh E - 2 * Real.cos (2 * Real.pi * k / N) := by
  have h1 : 1 < Real.cosh E := Real.one_lt_cosh.2 hE.ne'
  have h2 := Real.cos_le_one (2 * Real.pi * k / N)
  linarith

theorem ring_energy (N : ℕ) (hN : 0 < N) (E : ℝ) (hE : 0 < E) :
    -(1 / (N : ℝ)) * Real.log ((∏ k ∈ range N, Real.sqrt (2 * Real.pi / (2 * Real.cosh E - 2 * Real.cos (2 * Real.pi * k / N)))) /
      Real.sqrt (2 * Real.pi) ^ N) = 1 / (2 * N) * Real.log (2 * Real.cosh (N * E) - 2) := by
  have hpos := mode_values_pos N E hE
  have hπ : 0 < 2 * Real.pi := by positivity
  have hS : ∑ k ∈ range N, Real.log (2 * Real.cosh E - 2 * Real.cos (2 * Real.pi * k / N)) =
      Real.log (2 * Real.cosh (N * E) - 2) := by
    rw [← Real.log_prod (fun k _ => (hpos k).ne'), ring_product N hN E]
  have hsq : ∀ k : ℕ, 0 < Real.sqrt (2 * Real.pi / (2 * Real.cosh E - 2 * Real.cos (2 * Real.pi * k / N))) :=
    fun k => Real.sqrt_pos.2 (div_pos hπ (hpos k))
  have ht : ∀ k ∈ range N, Real.log (Real.sqrt (2 * Real.pi / (2 * Real.cosh E - 2 * Real.cos (2 * Real.pi * k / N)))) =
      (Real.log (2 * Real.pi) - Real.log (2 * Real.cosh E - 2 * Real.cos (2 * Real.pi * k / N))) / 2 := by
    intro k _
    rw [Real.log_sqrt (div_pos hπ (hpos k)).le, Real.log_div hπ.ne' (hpos k).ne']
  have hP : 0 < ∏ k ∈ range N, Real.sqrt (2 * Real.pi / (2 * Real.cosh E - 2 * Real.cos (2 * Real.pi * k / N))) :=
    Finset.prod_pos (fun k _ => hsq k)
  rw [Real.log_div hP.ne' (pow_ne_zero _ (Real.sqrt_pos.2 hπ).ne'), Real.log_prod (fun k _ => (hsq k).ne'),
    Finset.sum_congr rfl ht, Real.log_pow, Real.log_sqrt hπ.le, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, hS]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

theorem ring_energy_split (N : ℕ) (hN : 0 < N) (E : ℝ) (hE : 0 < E) :
    1 / (2 * N) * Real.log (2 * Real.cosh (N * E) - 2) = E / 2 + 1 / (N : ℝ) * Real.log (1 - Real.exp (-(N * E))) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNE : 0 < (N : ℝ) * E := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                   positivity
  have hx : Real.exp (-(N * E)) < 1 := by
    have := Real.exp_lt_exp.2 (show -((N : ℝ) * E) < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h1 : 0 < 1 - Real.exp (-(N * E)) := by linarith
  have e : 2 * Real.cosh (N * E) - 2 = Real.exp (N * E) * (1 - Real.exp (-(N * E))) ^ 2 := by
    rw [Real.cosh_eq]
    have : Real.exp (N * E) * Real.exp (-(N * E)) = 1 := by rw [← Real.exp_add]; simp
    linear_combination (2 - Real.exp (-(N * E))) * this
  rw [e, Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ h1.ne'), Real.log_exp, Real.log_pow]
  field_simp
  push_cast
  ring

theorem ring_energy_limit (E : ℝ) (hE : 0 < E) :
    Tendsto (fun N : ℕ => 1 / (2 * (N : ℝ)) * Real.log (2 * Real.cosh (N * E) - 2)) atTop (𝓝 (E / 2)) := by
  have hexp : Tendsto (fun N : ℕ => Real.exp (-((N : ℝ) * E))) atTop (𝓝 0) := by
    have h := tendsto_natCast_atTop_atTop.atTop_mul_const hE
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h
  have hlog : Tendsto (fun N : ℕ => Real.log (1 - Real.exp (-((N : ℝ) * E)))) atTop (𝓝 0) := by
    have hc : ContinuousAt (fun x : ℝ => Real.log (1 - x)) 0 :=
      (continuousAt_const.sub continuousAt_id).log (by norm_num)
    have := hc.tendsto.comp hexp
    simpa using this
  have hinv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have L := (hinv.mul hlog).const_add (E / 2)
  rw [mul_zero, add_zero] at L
  refine L.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  exact (ring_energy_split N hN E hE).symm

theorem ring_energy_count (N : ℕ) (hN : 0 < N) (E : ℝ) (hE : 0 < E) :
    HasDerivAt (fun x : ℝ => x / 2 + 1 / (N : ℝ) * Real.log (1 - Real.exp (-(N * x))))
      (1 / 2 + 1 / (Real.exp (N * E) - 1)) E := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hNE : 0 < (N : ℝ) * E := by positivity
  have hx : Real.exp (-(N * E)) < 1 := by
    have := Real.exp_lt_exp.2 (show -((N : ℝ) * E) < 0 by linarith)
    rwa [Real.exp_zero] at this
  have h1 : 0 < 1 - Real.exp (-(N * E)) := by linarith
  have hin : HasDerivAt (fun x : ℝ => -((N : ℝ) * x)) (-(N : ℝ)) E := by
    simpa using ((hasDerivAt_id E).const_mul (N : ℝ)).neg
  have hexp := hin.exp
  have hlog := (hexp.const_sub 1).log h1.ne'
  have h := ((hasDerivAt_id E).div_const 2).add (hlog.const_mul (1 / (N : ℝ)))
  refine h.congr_deriv ?_
  have he1 : 1 < Real.exp (N * E) := by
    have := Real.exp_lt_exp.2 hNE
    rwa [Real.exp_zero] at this
  have hm : Real.exp (-(N * E)) * Real.exp (N * E) = 1 := by rw [← Real.exp_add]; simp
  have hne : Real.exp (N * E) - 1 ≠ 0 := by linarith
  field_simp
  rw [show Real.exp (-(↑N * E)) = (Real.exp (N * E))⁻¹ by rw [Real.exp_neg]]
  field_simp

theorem half_share_rate (ω : ℝ) (hω : 0 ≤ ω) :
    2 * Real.cosh (2 * Real.arsinh (ω / 2)) = 2 + ω ^ 2 ∧ 2 * Real.sinh (2 * Real.arsinh (ω / 2) / 2) = ω ∧
      2 * Real.arsinh (ω / 2) ≤ ω := by
  have hs : Real.sinh (Real.arsinh (ω / 2)) = ω / 2 := Real.sinh_arsinh _
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.cosh_two_mul]
    have h := Real.cosh_sq_sub_sinh_sq (Real.arsinh (ω / 2))
    rw [hs] at h
    nlinarith [h]
  · rw [show 2 * Real.arsinh (ω / 2) / 2 = Real.arsinh (ω / 2) by ring, hs]
    ring
  · have h1 : Real.arsinh (ω / 2) ≤ ω / 2 := by
      rw [← Real.sinh_le_sinh, hs]
      exact Real.self_le_sinh_iff.2 (by linarith)
    linarith

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
