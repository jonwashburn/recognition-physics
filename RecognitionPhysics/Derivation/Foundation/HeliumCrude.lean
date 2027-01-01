import RecognitionPhysics.Derivation.Foundation.HeliumSlices
import RecognitionPhysics.Derivation.Foundation.HydrogenLowerBound
import RecognitionPhysics.Derivation.Foundation.HeliumUpper

namespace RecognitionPhysics.Derivation.Foundation.HeliumCrude

open MeasureTheory Set Metric AtomicForms HylleraasSix HeliumSlices VariationalGround
  HydrogenLowerBound

noncomputable section

theorem oneElectron_Z2 {f : Space 3 → ℝ} (hf : Admissible f) :
    -2 * integ (fun x => f x ^ 2) ≤
      (1 / 2) * integ (kineticDensity f) - 2 * integ (fun x => f x ^ 2 / ‖x‖) := by
  have hg := admissible_dilate (l := 1 / 2) (by norm_num) hf
  have h := hydrogen_form_lower hg
  have e1 : (∫ x, dilate (1 / 2) f x ^ 2) = 8 * integ (fun x => f x ^ 2) := by
    have := integral_dilate (fun z => f z ^ 2) (1 / 2)
    unfold integ at this ⊢
    simp only [dilate]
    rw [this]; norm_num
  have e2 : (∫ x, kineticDensity (dilate (1 / 2) f) x) = 2 * integ (kineticDensity f) := by
    have := kinetic_dilate f (1 / 2)
    unfold integ at this ⊢
    rw [this]; norm_num; ring
  have e3 : (∫ x, dilate (1 / 2) f x ^ 2 / ‖x‖) = 4 * integ (fun x => f x ^ 2 / ‖x‖) := by
    have := potential_dilate f (fun z => ‖z‖) (l := 1 / 2) (by norm_num)
      (fun z => by
        show ‖(1 / 2 : ℝ) • z‖ = 1 / 2 * ‖z‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)])
    unfold integ at this ⊢
    rw [this]; norm_num; ring
  rw [e1, e2, e3] at h
  linarith

variable {Φ : Space 6 → ℝ}

theorem adm_bounded (h : Admissible Φ) : ∃ M, 0 ≤ M ∧ ∀ z, |Φ z| ≤ M := by
  obtain ⟨⟨C, hC⟩, hs, _⟩ := h
  obtain ⟨M, hM⟩ := hC.continuous.bounded_above_of_compact_support hs
  exact ⟨max M 0, le_max_right _ _, fun z => by
    have := hM z; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩

theorem adm_ball (h : Admissible Φ) : ∃ R, 1 ≤ R ∧ tsupport Φ ⊆ ball 0 R := by
  obtain ⟨R, hR⟩ := h.2.1.isCompact.isBounded.subset_ball 0
  exact ⟨max R 1, le_max_right _ _, hR.trans (ball_subset_ball (le_max_left _ _))⟩

theorem adm_zero (h : Admissible Φ) {R : ℝ} (hR : tsupport Φ ⊆ ball 0 R) {z : Space 6}
    (hz : R ≤ ‖z‖) : Φ z = 0 := by
  by_contra hne
  have := hR (subset_tsupport _ hne)
  rw [mem_ball, dist_zero_right] at this
  linarith

theorem adm_sq_int (h : Admissible Φ) : Integrable fun z => Φ z ^ 2 := by
  have hc : Continuous ((fun t : ℝ => t ^ 2) ∘ Φ) := (continuous_pow 2).comp h.1.choose_spec.continuous
  have hs : HasCompactSupport ((fun t : ℝ => t ^ 2) ∘ Φ) :=
    h.2.1.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  exact hc.integrable_of_hasCompactSupport hs

theorem kin_zero_out (h : Admissible Φ) {R : ℝ} (hR : tsupport Φ ⊆ ball 0 R) {z : Space 6}
    (hz : R ≤ ‖z‖) : kineticDensity Φ z = 0 := by
  have hnot : z ∉ tsupport Φ := fun hm => by
    have := hR hm; rw [mem_ball, dist_zero_right] at this; linarith
  have hev := (notMem_tsupport_iff_eventuallyEq.mp hnot)
  unfold kineticDensity
  rw [hev.fderiv_eq]
  simp

theorem kin_le (h : Admissible Φ) : ∃ K, ∀ z, kineticDensity Φ z ≤ K := by
  obtain ⟨⟨C, hC⟩, _, _⟩ := h
  refine ⟨6 * (C : ℝ) ^ 2, fun z => ?_⟩
  have hb : ‖fderiv ℝ Φ z‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ hC
  unfold kineticDensity
  have : ∀ i : Fin 6, (fderiv ℝ Φ z (EuclideanSpace.single i 1)) ^ 2 ≤ (C : ℝ) ^ 2 := by
    intro i
    have h1 := (fderiv ℝ Φ z).le_opNorm (EuclideanSpace.single i 1)
    rw [EuclideanSpace.norm_single, norm_one, mul_one] at h1
    have h2 : |fderiv ℝ Φ z (EuclideanSpace.single i 1)| ≤ C := by
      rw [← Real.norm_eq_abs]; exact h1.trans hb
    nlinarith [abs_nonneg (fderiv ℝ Φ z (EuclideanSpace.single i 1)),
      sq_abs (fderiv ℝ Φ z (EuclideanSpace.single i 1))]
  calc ∑ i, (fderiv ℝ Φ z (EuclideanSpace.single i 1)) ^ 2 ≤ ∑ _i : Fin 6, (C : ℝ) ^ 2 :=
        Finset.sum_le_sum fun i _ => this i
    _ = 6 * (C : ℝ) ^ 2 := by simp

theorem kin_meas (Φ : Space 6 → ℝ) : Measurable (kineticDensity Φ) := by
  unfold kineticDensity
  exact Finset.measurable_sum _ fun i _ => (measurable_fderiv_apply_const ℝ _ _).pow_const 2

theorem kin1_meas (Φ : Space 6 → ℝ) : Measurable (kin1 Φ) := by
  unfold kin1
  exact Finset.measurable_sum _ fun i _ => (measurable_fderiv_apply_const ℝ _ _).pow_const 2

theorem kin2_meas (Φ : Space 6 → ℝ) : Measurable (kin2 Φ) := by
  unfold kin2
  exact Finset.measurable_sum _ fun i _ => (measurable_fderiv_apply_const ℝ _ _).pow_const 2

theorem kin1_nonneg (Φ : Space 6 → ℝ) (z : Space 6) : 0 ≤ kin1 Φ z :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

theorem kin2_nonneg (Φ : Space 6 → ℝ) (z : Space 6) : 0 ≤ kin2 Φ z :=
  Finset.sum_nonneg fun i _ => sq_nonneg _

theorem int_of_bdd_ball {g : Space 6 → ℝ} (hm : Measurable g) {K R : ℝ}
    (hK : ∀ z, |g z| ≤ K) (hR : ∀ z, R ≤ ‖z‖ → g z = 0) : Integrable g := by
  have hint : Integrable ((ball (0 : Space 6) R).indicator fun _ => K) :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const (measure_ball_lt_top).ne)
  refine hint.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z ∈ ball (0 : Space 6) R
  · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]; exact hK z
  · rw [mem_ball, dist_zero_right, not_lt] at hz
    rw [hR z hz, norm_zero]
    have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK z)
    by_cases hz' : z ∈ ball (0 : Space 6) R
    · rw [Set.indicator_of_mem hz']; exact hK0
    · rw [Set.indicator_of_notMem hz']

theorem kin1_int (h : Admissible Φ) : Integrable (kin1 Φ) := by
  obtain ⟨K, hK⟩ := kin_le h
  obtain ⟨R, _, hR⟩ := adm_ball h
  refine int_of_bdd_ball (kin1_meas Φ) (K := K) (R := R) (fun z => ?_) (fun z hz => ?_)
  · rw [abs_of_nonneg (kin1_nonneg Φ z)]
    have := hK z; rw [kin_split] at this; linarith [kin2_nonneg Φ z]
  · have := kin_zero_out h hR hz; rw [kin_split] at this
    linarith [kin1_nonneg Φ z, kin2_nonneg Φ z]

theorem kin2_int (h : Admissible Φ) : Integrable (kin2 Φ) := by
  obtain ⟨K, hK⟩ := kin_le h
  obtain ⟨R, _, hR⟩ := adm_ball h
  refine int_of_bdd_ball (kin2_meas Φ) (K := K) (R := R) (fun z => ?_) (fun z hz => ?_)
  · rw [abs_of_nonneg (kin2_nonneg Φ z)]
    have := hK z; rw [kin_split] at this; linarith [kin1_nonneg Φ z]
  · have := kin_zero_out h hR hz; rw [kin_split] at this
    linarith [kin1_nonneg Φ z, kin2_nonneg Φ z]

theorem invNormBall_nonneg (R : ℝ) (x : Space 3) : 0 ≤ invNormBall R x := by
  unfold invNormBall; split_ifs <;> positivity

theorem ind_nonneg (R : ℝ) (x : Space 3) :
    0 ≤ (ball (0 : Space 3) R).indicator (fun _ => (1 : ℝ)) x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem ind_int (R : ℝ) : Integrable ((ball (0 : Space 3) R).indicator fun _ => (1 : ℝ)) :=
  (integrable_indicator_iff (f := fun _ : Space 3 => (1 : ℝ)) measurableSet_ball).mpr
    (integrableOn_const (C := (1 : ℝ)) (measure_ball_lt_top).ne)

theorem pot1_int (h : Admissible Φ) : Integrable fun z => Φ z ^ 2 / r1 z := by
  obtain ⟨M, hM0, hM⟩ := adm_bounded h
  obtain ⟨R, _, hR⟩ := adm_ball h
  set G : Space 6 → ℝ := fun z =>
    (M ^ 2 * invNormBall R (pos1 z)) * (ball (0 : Space 3) R).indicator (fun _ => (1 : ℝ)) (pos2 z)
    with hG
  have hGint : Integrable G := by
    have hprod : Integrable (fun p : Space 3 × Space 3 =>
        (M ^ 2 * invNormBall R p.1) * (ball (0 : Space 3) R).indicator (fun _ => (1 : ℝ)) p.2) :=
      Integrable.mul_prod ((invNormBall_integrable R).const_mul (M ^ 2)) (ind_int R)
    refine (joinEquiv_mp.integrable_comp_emb joinEquiv.measurableEmbedding).mp ?_
    refine hprod.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [hG, Function.comp, joinEquiv_apply, pos1_join, pos2_join]
  have hmeas : Measurable fun z => Φ z ^ 2 / r1 z :=
    (h.1.choose_spec.continuous.pow 2).measurable.div (by unfold r1; fun_prop)
  refine hGint.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hnn : 0 ≤ Φ z ^ 2 / r1 z := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  by_cases hz : ‖z‖ < R
  · have h1 : ‖pos1 z‖ < R := lt_of_le_of_lt (HeliumUpper.norm_pos1_le z) hz
    have h2 : pos2 z ∈ ball (0 : Space 3) R := by
      rw [mem_ball, dist_zero_right]; exact lt_of_le_of_lt (HeliumUpper.norm_pos2_le z) hz
    simp only [hG, invNormBall, if_pos h1, Set.indicator_of_mem h2, mul_one]
    rw [r1_eq]
    have hsq : Φ z ^ 2 ≤ M ^ 2 := by
      have := hM z; nlinarith [abs_nonneg (Φ z), sq_abs (Φ z)]
    rcases eq_or_lt_of_le (norm_nonneg (pos1 z)) with h0 | hpos
    · rw [← h0]; simp
    · rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
  · push_neg at hz
    rw [adm_zero h hR hz]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact mul_nonneg (mul_nonneg (sq_nonneg M) (invNormBall_nonneg R _)) (ind_nonneg R _)

theorem pot2_int (h : Admissible Φ) : Integrable fun z => Φ z ^ 2 / r2 z := by
  obtain ⟨M, hM0, hM⟩ := adm_bounded h
  obtain ⟨R, _, hR⟩ := adm_ball h
  set G : Space 6 → ℝ := fun z =>
    (ball (0 : Space 3) R).indicator (fun _ => (1 : ℝ)) (pos1 z) * (M ^ 2 * invNormBall R (pos2 z))
    with hG
  have hGint : Integrable G := by
    have hprod : Integrable (fun p : Space 3 × Space 3 =>
        (ball (0 : Space 3) R).indicator (fun _ => (1 : ℝ)) p.1 * (M ^ 2 * invNormBall R p.2)) :=
      Integrable.mul_prod (ind_int R) ((invNormBall_integrable R).const_mul (M ^ 2))
    refine (joinEquiv_mp.integrable_comp_emb joinEquiv.measurableEmbedding).mp ?_
    refine hprod.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [hG, Function.comp, joinEquiv_apply, pos1_join, pos2_join]
  have hmeas : Measurable fun z => Φ z ^ 2 / r2 z :=
    (h.1.choose_spec.continuous.pow 2).measurable.div (by unfold r2; fun_prop)
  refine hGint.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hnn : 0 ≤ Φ z ^ 2 / r2 z := div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  by_cases hz : ‖z‖ < R
  · have h2 : ‖pos2 z‖ < R := lt_of_le_of_lt (HeliumUpper.norm_pos2_le z) hz
    have h1 : pos1 z ∈ ball (0 : Space 3) R := by
      rw [mem_ball, dist_zero_right]; exact lt_of_le_of_lt (HeliumUpper.norm_pos1_le z) hz
    simp only [hG, invNormBall, if_pos h2, Set.indicator_of_mem h1, one_mul]
    rw [r2_eq]
    have hsq : Φ z ^ 2 ≤ M ^ 2 := by
      have := hM z; nlinarith [abs_nonneg (Φ z), sq_abs (Φ z)]
    rcases eq_or_lt_of_le (norm_nonneg (pos2 z)) with h0 | hpos
    · rw [← h0]; simp
    · rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
  · push_neg at hz
    rw [adm_zero h hR hz]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact mul_nonneg (ind_nonneg R _) (mul_nonneg (sq_nonneg M) (invNormBall_nonneg R _))

theorem ae_diff_yx (h : Admissible Φ) : ∀ᵐ y : Space 3, ∀ᵐ x : Space 3, DifferentiableAt ℝ Φ (join x y) := by
  obtain ⟨⟨C, hC⟩, _, _⟩ := h
  have hp := ae_join (hC.ae_differentiableAt (μ := volume))
  have hq : ∀ᵐ q : Space 3 × Space 3, DifferentiableAt ℝ Φ (join q.2 q.1) :=
    (Measure.measurePreserving_swap (μ := (volume : Measure (Space 3)))
      (ν := (volume : Measure (Space 3)))).quasiMeasurePreserving.ae hp
  exact Measure.ae_ae_of_ae_prod hq

theorem ae_diff_xy (h : Admissible Φ) : ∀ᵐ x : Space 3, ∀ᵐ y : Space 3, DifferentiableAt ℝ Φ (join x y) := by
  obtain ⟨⟨C, hC⟩, _, _⟩ := h
  exact Measure.ae_ae_of_ae_prod (ae_join (hC.ae_differentiableAt (μ := volume)))

theorem zero_slice_kin {f : Space 3 → ℝ} (hf : ∀ x, f x = 0) (x : Space 3) : kineticDensity f x = 0 := by
  have : f = fun _ => 0 := funext hf
  subst this
  simp [kineticDensity]

theorem electron1 (h : Admissible Φ) :
    -2 * integ (fun z => Φ z ^ 2) ≤ (1 / 2) * integ (kin1 Φ) - 2 * integ (fun z => Φ z ^ 2 / r1 z) := by
  have iN := integrable_join (adm_sq_int h)
  have iK := integrable_join (kin1_int h)
  have iV := integrable_join (pot1_int h)
  have eN : integ (fun z => Φ z ^ 2) = ∫ y, ∫ x, Φ (join x y) ^ 2 := by
    unfold integ; rw [integral_join]; exact integral_prod_symm _ iN
  have eK : integ (kin1 Φ) = ∫ y, ∫ x, kin1 Φ (join x y) := by
    unfold integ; rw [integral_join]; exact integral_prod_symm _ iK
  have eV : integ (fun z => Φ z ^ 2 / r1 z) = ∫ y, ∫ x, Φ (join x y) ^ 2 / ‖x‖ := by
    unfold integ; rw [integral_join]
    have := integral_prod_symm _ iV
    simp only [r1_eq, pos1_join] at this ⊢
    exact this
  have hpt : ∀ᵐ y : Space 3, -2 * ∫ x, Φ (join x y) ^ 2 ≤
      (1 / 2) * (∫ x, kin1 Φ (join x y)) - 2 * ∫ x, Φ (join x y) ^ 2 / ‖x‖ := by
    filter_upwards [ae_diff_yx h] with y hy
    have hA : ∫ x, kin1 Φ (join x y) = ∫ x, kineticDensity (fun x' => Φ (join x' y)) x :=
      integral_congr_ae (hy.mono fun x hx => (kin_slice1 Φ x y hx).symm)
    rw [hA]
    by_cases hne : ∃ x, Φ (join x y) ≠ 0
    · exact oneElectron_Z2 (slice1_admissible Φ h y hne)
    · push_neg at hne
      simp [hne, kineticDensity]
  rw [eN, eK, eV]
  have i1 : Integrable fun y => ∫ x, Φ (join x y) ^ 2 := by simpa using iN.integral_prod_right
  have i2 : Integrable fun y => ∫ x, kin1 Φ (join x y) := by simpa using iK.integral_prod_right
  have i3 : Integrable fun y => ∫ x, Φ (join x y) ^ 2 / ‖x‖ := by
    simpa [r1_eq, pos1_join] using iV.integral_prod_right
  have hmono := integral_mono_ae (f := fun y => -2 * ∫ x, Φ (join x y) ^ 2)
    (g := fun y => (1 / 2) * (∫ x, kin1 Φ (join x y)) - 2 * ∫ x, Φ (join x y) ^ 2 / ‖x‖)
    (i1.const_mul (-2)) ((i2.const_mul (1 / 2)).sub (i3.const_mul 2)) hpt
  rw [integral_const_mul, integral_sub (i2.const_mul _) (i3.const_mul _), integral_const_mul,
    integral_const_mul] at hmono
  linarith

theorem electron2 (h : Admissible Φ) :
    -2 * integ (fun z => Φ z ^ 2) ≤ (1 / 2) * integ (kin2 Φ) - 2 * integ (fun z => Φ z ^ 2 / r2 z) := by
  have iN := integrable_join (adm_sq_int h)
  have iK := integrable_join (kin2_int h)
  have iV := integrable_join (pot2_int h)
  have eN : integ (fun z => Φ z ^ 2) = ∫ x, ∫ y, Φ (join x y) ^ 2 := by
    unfold integ; rw [integral_join]; exact integral_prod _ iN
  have eK : integ (kin2 Φ) = ∫ x, ∫ y, kin2 Φ (join x y) := by
    unfold integ; rw [integral_join]; exact integral_prod _ iK
  have eV : integ (fun z => Φ z ^ 2 / r2 z) = ∫ x, ∫ y, Φ (join x y) ^ 2 / ‖y‖ := by
    unfold integ; rw [integral_join]
    have := integral_prod _ iV
    simp only [r2_eq, pos2_join] at this ⊢
    exact this
  have hpt : ∀ᵐ x : Space 3, -2 * ∫ y, Φ (join x y) ^ 2 ≤
      (1 / 2) * (∫ y, kin2 Φ (join x y)) - 2 * ∫ y, Φ (join x y) ^ 2 / ‖y‖ := by
    filter_upwards [ae_diff_xy h] with x hx
    have hA : ∫ y, kin2 Φ (join x y) = ∫ y, kineticDensity (fun y' => Φ (join x y')) y :=
      integral_congr_ae (hx.mono fun y hy => (kin_slice2 Φ x y hy).symm)
    rw [hA]
    by_cases hne : ∃ y, Φ (join x y) ≠ 0
    · exact oneElectron_Z2 (slice2_admissible Φ h x hne)
    · push_neg at hne
      simp [hne, kineticDensity]
  rw [eN, eK, eV]
  have i1 : Integrable fun x => ∫ y, Φ (join x y) ^ 2 := by simpa using iN.integral_prod_left
  have i2 : Integrable fun x => ∫ y, kin2 Φ (join x y) := by simpa using iK.integral_prod_left
  have i3 : Integrable fun x => ∫ y, Φ (join x y) ^ 2 / ‖y‖ := by
    simpa [r2_eq, pos2_join] using iV.integral_prod_left
  have hmono := integral_mono_ae (f := fun x => -2 * ∫ y, Φ (join x y) ^ 2)
    (g := fun x => (1 / 2) * (∫ y, kin2 Φ (join x y)) - 2 * ∫ y, Φ (join x y) ^ 2 / ‖y‖)
    (i1.const_mul (-2)) ((i2.const_mul (1 / 2)).sub (i3.const_mul 2)) hpt
  rw [integral_const_mul, integral_sub (i2.const_mul _) (i3.const_mul _), integral_const_mul,
    integral_const_mul] at hmono
  linarith

theorem helium_crude (h : Admissible Φ) : -4 * normSq Φ ≤ heliumEnergy (1 / 2) 1 2 Φ := by
  have e1 := electron1 h
  have e2 := electron2 h
  have hk : integ (kineticDensity Φ) = integ (kin1 Φ) + integ (kin2 Φ) := by
    unfold integ
    rw [← integral_add (kin1_int h) (kin2_int h)]
    congr 1; funext z; exact kin_split Φ z
  have hee : 0 ≤ integ fun z => Φ z ^ 2 / r12 z :=
    integral_nonneg fun z => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)
  unfold heliumEnergy normSq
  rw [hk]
  linarith

theorem helium_bounded_below : BoundedBelow (heliumProblem (1 / 2) 1 2) := by
  refine ⟨-4, ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have hN := normSq_pos hφ
  unfold rayleigh
  simp only [heliumProblem]
  rw [le_div_iff₀ hN]
  exact helium_crude hφ

theorem helium_upper_bound : groundEnergy (heliumProblem (1 / 2) 1 2) ≤ -(29036 / 10000) :=
  HeliumUpper.helium_upper helium_bounded_below

end

end RecognitionPhysics.Derivation.Foundation.HeliumCrude
