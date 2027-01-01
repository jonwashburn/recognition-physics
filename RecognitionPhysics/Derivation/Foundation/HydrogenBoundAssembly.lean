import RecognitionPhysics.Derivation.Foundation.HydrogenLowerBoundEps

namespace RecognitionPhysics.Derivation.Foundation.HydrogenBoundAssembly

open MeasureTheory AtomicForms HydrogenFieldReg HydrogenLowerBoundEps Metric

noncomputable section

variable {φ : Space 3 → ℝ}

abbrev dφ (φ : Space 3 → ℝ) (i : Fin 3) (x : Space 3) : ℝ := lineDeriv ℝ φ x (e i)

theorem norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e, EuclideanSpace.norm_single]

theorem dφ_bound {C : NNReal} (hC : LipschitzWith C φ) (i : Fin 3) (x : Space 3) :
    |dφ φ i x| ≤ C := by
  have := norm_lineDeriv_le_of_lipschitz ℝ hC (x₀ := x) (v := e i)
  rw [norm_e, mul_one, Real.norm_eq_abs] at this
  exact this

theorem dφ_zero_off (i : Fin 3) (x : Space 3) (hx : x ∉ tsupport φ) : dφ φ i x = 0 := by
  have hnhds : φ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  unfold dφ
  rw [hnhds.lineDeriv_eq]
  simp [lineDeriv]

theorem dφ_meas {C : NNReal} (hC : LipschitzWith C φ) (i : Fin 3) :
    AEStronglyMeasurable (dφ φ i) volume :=
  aestronglyMeasurable_lineDeriv hC.continuous volume

theorem dφ_integrable (h : Admissible φ) (i : Fin 3) : Integrable (dφ φ i) := by
  obtain ⟨C, hC⟩ := h.1
  have hK : IsCompact (tsupport φ) := h.2.1.isCompact
  have hind : Integrable ((tsupport φ).indicator fun _ => (1 : ℝ)) :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator
      (isClosed_tsupport φ).measurableSet
  have heq : dφ φ i = fun x => dφ φ i x * (tsupport φ).indicator (fun _ => (1 : ℝ)) x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx, dφ_zero_off i x hx]
  rw [heq]
  exact hind.bdd_mul (dφ_meas hC i)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact dφ_bound hC i x)

theorem uReg_cont {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) : Continuous (uReg ε i) :=
  (HydrogenLowerBoundEps.uReg_contDiff hε i).continuous

theorem uReg_abs_le {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) (x : Space 3) : |uReg ε i x| ≤ 1 := by
  have hsum := uReg_sq_sum_le hε x
  have hi : uReg ε i x ^ 2 ≤ ∑ j, uReg ε j x ^ 2 :=
    Finset.single_le_sum (f := fun j => uReg ε j x ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  exact (sq_le_one_iff_abs_le_one _).mp (hi.trans hsum)

theorem sReg_ge {ε : ℝ} (x : Space 3) : |ε| ≤ sReg ε x := by
  unfold sReg
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖x‖])

theorem inv_sReg_le {ε : ℝ} (hε : ε ≠ 0) (x : Space 3) : 1 / sReg ε x ≤ 1 / |ε| :=
  one_div_le_one_div_of_le (abs_pos.mpr hε) (sReg_ge x)

theorem sReg_cont {ε : ℝ} (hε : ε ≠ 0) : Continuous (sReg ε) := by
  unfold sReg
  fun_prop

theorem div_eq_fun {ε : ℝ} (hε : ε ≠ 0) :
    (fun x => ∑ i, lineDeriv ℝ (uReg ε i) x (e i)) =
      fun x => 3 / sReg ε x - ‖x‖ ^ 2 / sReg ε x ^ 3 := by
  funext x
  exact div_uReg hε x

theorem div_bound {ε : ℝ} (hε : ε ≠ 0) (x : Space 3) :
    |∑ i, lineDeriv ℝ (uReg ε i) x (e i)| ≤ 3 / |ε| := by
  have hs := sReg_pos hε x
  have hlo := div_uReg_ge hε x
  have hd := div_uReg hε x
  have hup : ∑ i, lineDeriv ℝ (uReg ε i) x (e i) ≤ 3 / sReg ε x := by
    rw [hd]; have : 0 ≤ ‖x‖ ^ 2 / sReg ε x ^ 3 := by positivity
    linarith
  have h3 : 3 / sReg ε x ≤ 3 / |ε| := by
    have := inv_sReg_le hε x
    calc 3 / sReg ε x = 3 * (1 / sReg ε x) := by ring
      _ ≤ 3 * (1 / |ε|) := by linarith
      _ = 3 / |ε| := by ring
  have h0 : 0 ≤ ∑ i, lineDeriv ℝ (uReg ε i) x (e i) := le_trans (by positivity) hlo
  rw [abs_of_nonneg h0]
  linarith

theorem axis_deriv_eq_fun {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) :
    (fun x => lineDeriv ℝ (uReg ε i) x (e i)) =
      fun x => 1 / sReg ε x - x i ^ 2 / sReg ε x ^ 3 := by
  funext x
  exact lineDeriv_uReg hε i x

theorem axis_deriv_bound {ε : ℝ} (hε : ε ≠ 0) (i : Fin 3) (x : Space 3) :
    |lineDeriv ℝ (uReg ε i) x (e i)| ≤ 2 / |ε| := by
  rw [lineDeriv_uReg hε i x]
  have hs := sReg_pos hε x
  have hsq := sReg_sq (ε := ε) x
  have hxi : x i ^ 2 ≤ sReg ε x ^ 2 := by
    rw [hsq, norm_sq_eq_sum]
    have : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg ε]
  have h2 : x i ^ 2 / sReg ε x ^ 3 ≤ 1 / sReg ε x := by
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith
  have h1 := inv_sReg_le hε x
  have h0 : 0 ≤ x i ^ 2 / sReg ε x ^ 3 := by positivity
  have h22 : 2 / |ε| = 2 * (1 / |ε|) := by ring
  have hpos : 0 < 1 / |ε| := by have := abs_pos.mpr hε; positivity
  rw [abs_le, h22]
  constructor
  · linarith
  · linarith

theorem hydrogen_bound_eps (h : Admissible φ) {ε : ℝ} (hε : ε ≠ 0) :
    -(1 / 2) * (∫ x, φ x ^ 2) ≤
      (1 / 2) * (∫ x, kineticDensity φ x) - ∫ x, φ x ^ 2 / sReg ε x := by
  obtain ⟨C, hC⟩ := h.1
  have hφ := admissible_integrable h
  have hφ2 := admissible_sq_integrable h
  have hφmeas : AEStronglyMeasurable φ volume := hC.continuous.aestronglyMeasurable
  have humeas : ∀ i, AEStronglyMeasurable (uReg ε i) volume :=
    fun i => (uReg_cont hε i).aestronglyMeasurable

  have hA : ∀ i, Integrable fun x => dφ φ i x ^ 2 := by
    intro i
    have := (dφ_integrable h i).bdd_mul (dφ_meas hC i)
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact dφ_bound hC i x)
    simpa [sq] using this
  have hB : ∀ i, Integrable fun x => 2 * φ x * dφ φ i x * uReg ε i x := by
    intro i
    have hm : AEStronglyMeasurable (fun x => 2 * dφ φ i x * uReg ε i x) volume :=
      ((dφ_meas hC i).const_mul 2).mul (humeas i)
    have := hφ.bdd_mul hm (c := 2 * C) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h1 := dφ_bound hC i x
      have h2 := uReg_abs_le hε i x
      have : |(2 : ℝ)| = 2 := by norm_num
      rw [this]
      nlinarith [abs_nonneg (dφ φ i x), abs_nonneg (uReg ε i x)])
    convert this using 2 with x
    ring
  have hU : Integrable fun x => φ x ^ 2 * ∑ i, uReg ε i x ^ 2 := by
    have hm : AEStronglyMeasurable (fun x => ∑ i, uReg ε i x ^ 2) volume :=
      (continuous_finset_sum _ fun i _ => (uReg_cont hε i).pow 2).aestronglyMeasurable
    exact hφ2.mul_bdd hm (c := 1) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact uReg_sq_sum_le hε x)
  have hS : Integrable fun x => φ x ^ 2 / sReg ε x := by
    have hm : AEStronglyMeasurable (fun x => 1 / sReg ε x) volume :=
      (continuous_const.div (sReg_cont hε) fun x => (sReg_pos hε x).ne').aestronglyMeasurable
    have := hφ2.mul_bdd hm (c := 1 / |ε|) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (by have := sReg_pos hε x; positivity)]
      exact inv_sReg_le hε x)
    convert this using 2 with x
    ring
  have hD : Integrable fun x => φ x ^ 2 * ∑ i, lineDeriv ℝ (uReg ε i) x (e i) := by
    have hm : AEStronglyMeasurable (fun x => ∑ i, lineDeriv ℝ (uReg ε i) x (e i)) volume := by
      rw [div_eq_fun hε]
      exact (((continuous_const.div (sReg_cont hε) fun x => (sReg_pos hε x).ne')).sub
        ((continuous_norm.pow 2).div ((sReg_cont hε).pow 3) fun x =>
          pow_ne_zero 3 (sReg_pos hε x).ne')).aestronglyMeasurable
    exact hφ2.mul_bdd hm (c := 3 / |ε|) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact div_bound hε x)
  have hP : ∀ i, Integrable fun x => lineDeriv ℝ (uReg ε i) x (e i) * φ x ^ 2 := by
    intro i
    have hm : AEStronglyMeasurable (fun x => lineDeriv ℝ (uReg ε i) x (e i)) volume := by
      rw [axis_deriv_eq_fun hε i]
      exact (((continuous_const.div (sReg_cont hε) fun x => (sReg_pos hε x).ne')).sub
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow 2).div ((sReg_cont hε).pow 3)
          fun x => pow_ne_zero 3 (sReg_pos hε x).ne')).aestronglyMeasurable
    exact hφ2.bdd_mul hm (c := 2 / |ε|) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact axis_deriv_bound hε i x)

  have hQ : 0 ≤ ∫ x, ∑ i, (dφ φ i x + φ x * uReg ε i x) ^ 2 :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hexp : (fun x => ∑ i, (dφ φ i x + φ x * uReg ε i x) ^ 2) =
      fun x => (∑ i, dφ φ i x ^ 2 + ∑ i, 2 * φ x * dφ φ i x * uReg ε i x) +
        φ x ^ 2 * ∑ i, uReg ε i x ^ 2 := by
    funext x
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hAsum : Integrable fun x => ∑ i, dφ φ i x ^ 2 :=
    integrable_finset_sum _ fun i _ => hA i
  have hBsum : Integrable fun x => ∑ i, 2 * φ x * dφ φ i x * uReg ε i x :=
    integrable_finset_sum _ fun i _ => hB i
  have hAB : Integrable fun x => ∑ i, dφ φ i x ^ 2 + ∑ i, 2 * φ x * dφ φ i x * uReg ε i x :=
    hAsum.add hBsum
  rw [hexp, integral_add hAB hU, integral_add hAsum hBsum,
    integral_finset_sum _ fun i _ => hA i, integral_finset_sum _ fun i _ => hB i] at hQ

  have hmid : ∀ i, ∫ x, 2 * φ x * dφ φ i x * uReg ε i x =
      -∫ x, lineDeriv ℝ (uReg ε i) x (e i) * φ x ^ 2 := by
    intro i
    have hae : (fun x => 2 * φ x * dφ φ i x * uReg ε i x) =ᵐ[volume]
        fun x => lineDeriv ℝ (fun y => φ y ^ 2) x (e i) * uReg ε i x := by
      filter_upwards [hC.ae_lineDifferentiableAt (μ := volume) (e i)] with x hx
      rw [lineDeriv_sq x (e i) hx]
    rw [integral_congr_ae hae, ibp_axis h hε i, neg_neg]
  have hsum_mid : ∑ i, ∫ x, 2 * φ x * dφ φ i x * uReg ε i x =
      -∫ x, φ x ^ 2 * ∑ i, lineDeriv ℝ (uReg ε i) x (e i) := by
    simp only [hmid, Finset.sum_neg_distrib]
    rw [← integral_finset_sum _ fun i _ => hP i]
    congr 1
    congr 1
    funext x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

  have hdiv : 2 * ∫ x, φ x ^ 2 / sReg ε x ≤ ∫ x, φ x ^ 2 * ∑ i, lineDeriv ℝ (uReg ε i) x (e i) := by
    rw [← integral_const_mul]
    apply integral_mono (hS.const_mul 2) hD
    intro x
    have := div_uReg_ge hε x
    have hp : 0 ≤ φ x ^ 2 := sq_nonneg _
    calc 2 * (φ x ^ 2 / sReg ε x) = φ x ^ 2 * (2 / sReg ε x) := by ring
      _ ≤ φ x ^ 2 * ∑ i, lineDeriv ℝ (uReg ε i) x (e i) := mul_le_mul_of_nonneg_left this hp

  have hnorm : ∫ x, φ x ^ 2 * ∑ i, uReg ε i x ^ 2 ≤ ∫ x, φ x ^ 2 := by
    apply integral_mono hU hφ2
    intro x
    have := uReg_sq_sum_le hε x
    have hp : 0 ≤ φ x ^ 2 := sq_nonneg _
    calc φ x ^ 2 * ∑ i, uReg ε i x ^ 2 ≤ φ x ^ 2 * 1 := mul_le_mul_of_nonneg_left this hp
      _ = φ x ^ 2 := mul_one _

  have hkin : ∑ i, ∫ x, dφ φ i x ^ 2 = ∫ x, kineticDensity φ x := by
    rw [← integral_finset_sum _ fun i _ => hA i]
    apply integral_congr_ae
    filter_upwards [hC.ae_differentiableAt (μ := volume)] with x hx
    simp only [kineticDensity, dφ, hx.lineDeriv_eq_fderiv]
  rw [hsum_mid, hkin] at hQ
  have hQ2 : 0 ≤ (∫ x, kineticDensity φ x) -
      (∫ x, φ x ^ 2 * ∑ i, lineDeriv ℝ (uReg ε i) x (e i)) +
        ∫ x, φ x ^ 2 * ∑ i, uReg ε i x ^ 2 := by
    simpa only [sub_eq_add_neg] using hQ
  linarith [hQ2, hdiv, hnorm]

end

end RecognitionPhysics.Derivation.Foundation.HydrogenBoundAssembly
