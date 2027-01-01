import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.CrossSpace

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open MeasureTheory Set Filter Topology

noncomputable section

theorem neg_log_le_sqrt (x : ℝ) (hx : 0 < x) :
    -Real.log (1 - Real.exp (-x)) ≤ 2 * Real.exp (-x / 2) / Real.sqrt x := by
  have hy0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hy1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1y : 0 < 1 - Real.exp (-x) := by linarith
  have hxy : x * Real.exp (-x) ≤ 1 - Real.exp (-x) := by
    have h1 := Real.add_one_le_exp x
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hhalf : Real.exp (-x / 2) * Real.exp (-x / 2) = Real.exp (-x) := by rw [← Real.exp_add]; ring_nf
  have hh0 : 0 < Real.exp (-x / 2) := Real.exp_pos _
  set s := Real.sqrt (1 - Real.exp (-x)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 h1y
  have hs2 : s ^ 2 = 1 - Real.exp (-x) := Real.sq_sqrt h1y.le
  have hs1 : s ≤ 1 := by nlinarith
  have k1 : -Real.log (1 - Real.exp (-x)) ≤ 2 * (s⁻¹ - 1) := by
    rw [← hs2, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hs0)
    rw [Real.log_inv] at this
    push_cast
    linarith
  have k2 : s⁻¹ - 1 ≤ Real.exp (-x) / s := by
    rw [show s⁻¹ - 1 = (1 - s) / s by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith) hs0.le
  have hsx : Real.sqrt x * Real.exp (-x / 2) ≤ s := by
    rw [hs, show Real.sqrt x * Real.exp (-x / 2) = Real.sqrt (x * Real.exp (-x)) by
      rw [Real.sqrt_mul hx.le, ← hhalf, Real.sqrt_mul_self hh0.le]]
    exact Real.sqrt_le_sqrt hxy
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have k3 : Real.exp (-x) / s ≤ Real.exp (-x / 2) / Real.sqrt x := by
    rw [div_le_div_iff₀ hs0 hsq, ← hhalf]
    nlinarith [mul_le_mul_of_nonneg_left hsx hh0.le]
  calc -Real.log (1 - Real.exp (-x)) ≤ 2 * (s⁻¹ - 1) := k1
    _ ≤ 2 * (Real.exp (-x) / s) := mul_le_mul_of_nonneg_left k2 (by norm_num)
    _ ≤ 2 * (Real.exp (-x / 2) / Real.sqrt x) := mul_le_mul_of_nonneg_left k3 (by norm_num)
    _ = 2 * Real.exp (-x / 2) / Real.sqrt x := by ring

def roundPsi (d r : ℝ) : ℝ := -Real.log (1 - Real.exp (-(2 * r * d)))

theorem roundPsi_nonneg (d r : ℝ) (hd : 0 < d) (hr : 0 ≤ r) : 0 ≤ roundPsi d r := by
  unfold roundPsi
  have h1 : Real.exp (-(2 * r * d)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [neg_nonneg]
  exact Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(2 * r * d))])

theorem roundPsi_anti (d : ℝ) (hd : 0 < d) : AntitoneOn (roundPsi d) (Ioi 0) := by
  intro s hs t ht hst
  have hs0 : (0 : ℝ) < s := hs
  unfold roundPsi
  rw [neg_le_neg_iff]
  have h1 : Real.exp (-(2 * s * d)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h2 : Real.exp (-(2 * t * d)) ≤ Real.exp (-(2 * s * d)) := Real.exp_le_exp.2 (by nlinarith)
  exact Real.log_le_log (by linarith) (by linarith)

theorem roundPsi_measurable (d : ℝ) : Measurable (roundPsi d) := by
  unfold roundPsi
  fun_prop

theorem roundPsi_le (d r : ℝ) (hd : 0 < d) (hr : 0 < r) :
    roundPsi d r ≤ 2 / Real.sqrt (2 * d) * (r ^ (-(1 : ℝ) / 2) * Real.exp (-d * r ^ (1 : ℝ))) := by
  have h := neg_log_le_sqrt (2 * r * d) (by positivity)
  unfold roundPsi
  have e1 : -(2 * r * d) / 2 = -d * r ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
  have e2 : Real.sqrt (2 * r * d) = Real.sqrt (2 * d) * r ^ ((1 : ℝ) / 2) := by
    rw [show 2 * r * d = (2 * d) * r by ring, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow r]
  have e3 : r ^ (-(1 : ℝ) / 2) = (r ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hr.le]
  rw [e1, e2] at h
  rw [e3]
  have hq : 0 < Real.sqrt (2 * d) := Real.sqrt_pos.2 (by positivity)
  have hr2 : 0 < r ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hr _
  calc -Real.log (1 - Real.exp (-(2 * r * d))) ≤ 2 * Real.exp (-d * r ^ (1 : ℝ)) / (Real.sqrt (2 * d) * r ^ ((1 : ℝ) / 2)) := h
    _ = 2 / Real.sqrt (2 * d) * ((r ^ ((1 : ℝ) / 2))⁻¹ * Real.exp (-d * r ^ (1 : ℝ))) := by field_simp

theorem roundPsi_integrable (d : ℝ) (hd : 0 < d) : IntegrableOn (roundPsi d) (Ioi 0) := by
  refine Integrable.mono' ((integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 : ℝ) / 2) (p := 1) (b := d) (by norm_num) le_rfl
    hd).const_mul (2 / Real.sqrt (2 * d))) (roundPsi_measurable d).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun r hr => ?_))
  have hr0 : (0 : ℝ) < r := hr
  rw [Real.norm_of_nonneg (roundPsi_nonneg d r hd hr0.le)]
  exact roundPsi_le d r hd hr0

theorem roundPsi_r2_integrable (d : ℝ) (hd : 0 < d) : IntegrableOn (fun r => r ^ 2 * roundPsi d r) (Ioi 0) := by
  have h := (plate_log_integrable d hd).neg
  refine IntegrableOn.congr_fun h (fun r _ => ?_) measurableSet_Ioi
  simp only [Pi.neg_apply, roundPsi]
  ring

theorem roundPsi_r_integrable (d : ℝ) (hd : 0 < d) : IntegrableOn (fun r => r * roundPsi d r) (Ioi 0) := by
  refine Integrable.mono' ((roundPsi_integrable d hd).add (roundPsi_r2_integrable d hd))
    (measurable_id.mul (roundPsi_measurable d)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun r hr => ?_))
  have hr0 : (0 : ℝ) < r := hr
  have hp := roundPsi_nonneg d r hd hr0.le
  rw [Real.norm_of_nonneg (mul_nonneg hr0.le hp)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (r - 1)]

theorem ae_ne_zero : ∀ᵐ x : ℝ, x ≠ 0 := by
  rw [ae_iff]
  simp

theorem abs_integrable (f : ℝ → ℝ) (hf : IntegrableOn f (Ioi 0)) : Integrable (fun x => f |x|) := by
  have hg : Integrable ((Ioi (0 : ℝ)).indicator f) := (integrable_indicator_iff measurableSet_Ioi).2 hf
  refine (hg.add hg.comp_neg).congr ?_
  filter_upwards [ae_ne_zero] with x hx
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 : x ∉ Ioi (0 : ℝ) := fun h' => absurd (mem_Ioi.1 h') (not_lt.2 h.le)
    have h2 : -x ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
    simp only [Pi.add_apply, indicator_of_notMem h1, indicator_of_mem h2, zero_add, abs_of_neg h]
  · have h1 : x ∈ Ioi (0 : ℝ) := mem_Ioi.2 h
    have h2 : -x ∉ Ioi (0 : ℝ) := fun h' => absurd (mem_Ioi.1 h') (by linarith)
    simp only [Pi.add_apply, indicator_of_mem h1, indicator_of_notMem h2, add_zero, abs_of_pos h]

theorem slice_psi_integrable (d : ℝ) (hd : 0 < d) (q : ℝ) :
    Integrable (fun y => roundPsi d (Real.sqrt (q ^ 2 + y ^ 2))) := by
  refine Integrable.mono' (abs_integrable _ (roundPsi_integrable d hd))
    ((roundPsi_measurable d).comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero] with y hy
  have hy0 : 0 < |y| := abs_pos.2 hy
  have hle : |y| ≤ Real.sqrt (q ^ 2 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])
  rw [Real.norm_of_nonneg (roundPsi_nonneg d _ hd (Real.sqrt_nonneg _))]
  exact roundPsi_anti d hd hy0 (lt_of_lt_of_le hy0 hle) hle

theorem lineInt_psi_nonneg (d : ℝ) (hd : 0 < d) (q : ℝ) : 0 ≤ lineInt (roundPsi d) q :=
  integral_nonneg (fun _ => roundPsi_nonneg d _ hd (Real.sqrt_nonneg _))

theorem lineInt_psi_anti (d : ℝ) (hd : 0 < d) : AntitoneOn (lineInt (roundPsi d)) (Ici 0) := by
  intro q hq q' hq' hqq
  have hq0 : (0 : ℝ) ≤ q := hq
  refine integral_mono_ae (slice_psi_integrable d hd q') (slice_psi_integrable d hd q) ?_
  filter_upwards [ae_ne_zero] with y hy
  have hy0 : 0 < y ^ 2 := by positivity
  have h1 : 0 < Real.sqrt (q ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt (q ^ 2 + y ^ 2) ≤ Real.sqrt (q' ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  exact roundPsi_anti d hd h1 (lt_of_lt_of_le h1 h2) h2

theorem plane_psi_integrable (d : ℝ) (hd : 0 < d) :
    Integrable (fun p : ℝ × ℝ => roundPsi d (Real.sqrt (p.1 ^ 2 + p.2 ^ 2))) :=
  (plane_radial_integrable _).2 (roundPsi_r_integrable d hd)

theorem space_integrable (g : ℝ → ℝ) (hg : IntegrableOn (fun r => r ^ 2 * g r) (Ioi 0)) :
    Integrable (fun p : ℝ × (ℝ × ℝ) => g (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) => g ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume (f := g), hd]
    simpa only [show (3 : ℕ) - 1 = 2 by norm_num, smul_eq_mul] using hg
  exact (spaceEquiv_mp.integrable_comp_emb spaceEquiv.measurableEmbedding).1
    (hint.congr (Eventually.of_forall (fun x => (spaceEquiv_norm g x).symm)))

theorem lineInt_psi_plane (d : ℝ) (hd : 0 < d) :
    Integrable (fun k : ℝ × ℝ => lineInt (roundPsi d) (Real.sqrt (k.1 ^ 2 + k.2 ^ 2))) ∧
      ∫ k : ℝ × ℝ, lineInt (roundPsi d) (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) =
        ∫ x : EuclideanSpace ℝ (Fin 3), roundPsi d ‖x‖ := by
  have hG := space_integrable (roundPsi d) (roundPsi_r2_integrable d hd)
  have hS : Integrable (Function.uncurry fun (k : ℝ × ℝ) (y : ℝ) => roundPsi d (Real.sqrt (y ^ 2 + k.1 ^ 2 + k.2 ^ 2))) :=
    hG.swap
  have e : ∀ k : ℝ × ℝ, lineInt (roundPsi d) (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) =
      ∫ y : ℝ, roundPsi d (Real.sqrt (y ^ 2 + k.1 ^ 2 + k.2 ^ 2)) := fun k => by
    unfold lineInt
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    funext y
    ring_nf
  refine ⟨?_, ?_⟩
  · have := hS.integral_prod_left
    refine this.congr (Eventually.of_forall (fun k => ?_))
    simp only [Function.uncurry_apply_pair]
    exact (e k).symm
  · simp only [e]
    rw [integral_integral_swap hS, space_split (roundPsi d) (roundPsi_r2_integrable d hd)]

theorem frequency_cross_exchange (d : ℝ) (hd : 0 < d) (h : ℝ) (hh : 0 < h) :
    ∫ ξ : ℝ, ∑' p : ℤ × ℤ, roundPsi d (Real.sqrt (ξ ^ 2 + (h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2)) =
      ∑' p : ℤ × ℤ, lineInt (roundPsi d) (Real.sqrt ((h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2)) := by
  have hpl := lineInt_psi_plane d hd
  have hsum := (plane_bounds (lineInt (roundPsi d)) (lineInt_psi_anti d hd) (fun x _ => lineInt_psi_nonneg d hd x)
    (lineInt_integrable _ (plane_psi_integrable d hd)).integrableOn hpl.1 h hh).1
  have e : ∀ p : ℤ × ℤ, lineInt (roundPsi d) (Real.sqrt ((h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2)) =
      ∫ ξ : ℝ, roundPsi d (Real.sqrt (ξ ^ 2 + (h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2)) := fun p => by
    unfold lineInt
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    funext y
    ring_nf
  have hint : ∀ p : ℤ × ℤ, Integrable (fun ξ : ℝ => roundPsi d (Real.sqrt (ξ ^ 2 + (h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2))) :=
    fun p => (slice_psi_integrable d hd (Real.sqrt ((h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2))).congr
      (Eventually.of_forall (fun ξ => by
        simp only
        rw [Real.sq_sqrt (by positivity)]
        ring_nf))
  rw [integral_tsum (fun p => (hint p).aestronglyMeasurable)]
  · exact tsum_congr (fun p => (e p).symm)
  · have hl : ∀ p : ℤ × ℤ, ∫⁻ ξ : ℝ, ‖roundPsi d (Real.sqrt (ξ ^ 2 + (h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2))‖ₑ =
        ENNReal.ofReal (lineInt (roundPsi d) (Real.sqrt ((h * (p.1 : ℝ)) ^ 2 + (h * (p.2 : ℝ)) ^ 2))) := fun p => by
      rw [e p, ofReal_integral_eq_lintegral_ofReal (hint p)
        (Eventually.of_forall (fun ξ => roundPsi_nonneg d _ hd (Real.sqrt_nonneg _)))]
      exact lintegral_congr (fun ξ => Real.enorm_eq_ofReal (roundPsi_nonneg d _ hd (Real.sqrt_nonneg _)))
    rw [tsum_congr hl, ← ENNReal.ofReal_tsum_of_nonneg (fun p => lineInt_psi_nonneg d hd _) hsum]
    exact ENNReal.ofReal_ne_top

theorem plates_energy_limit (d : ℝ) (hd : 0 < d) :
    Tendsto (fun L : ℝ => 1 / (2 * Real.pi) * ∫ ξ : ℝ, 1 / L ^ 2 * ∑ _σ : Fin 2, ∑' p : ℤ × ℤ, 1 / 2 * Real.log (1 -
        Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + (2 * Real.pi * p.1 / L) ^ 2 + (2 * Real.pi * p.2 / L) ^ 2))))) atTop
      (𝓝 (-(Real.pi ^ 2 / (720 * d ^ 3)))) := by
  have hpl := lineInt_psi_plane d hd
  have hL : Tendsto (fun L : ℝ => 2 * Real.pi / L) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with L hL
    exact div_pos (by positivity) hL
  have hlim := ((plane_limit (lineInt (roundPsi d)) (lineInt_psi_anti d hd) (fun x _ => lineInt_psi_nonneg d hd x)
    (lineInt_integrable _ (plane_psi_integrable d hd)).integrableOn hpl.1).comp hL).const_mul (-(1 / (8 * Real.pi ^ 3)))
  have hval : -(1 / (8 * Real.pi ^ 3)) * ∫ k : ℝ × ℝ, lineInt (roundPsi d) (Real.sqrt (k.1 ^ 2 + k.2 ^ 2)) =
      -(Real.pi ^ 2 / (720 * d ^ 3)) := by
    rw [hpl.2]
    have hp := plate_energy_space d hd
    rw [← hp.2, ← hp.1]
    unfold roundPsi
    rw [integral_neg]
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hE : ∀ ξ : ℝ, 1 / L ^ 2 * ∑ _σ : Fin 2, ∑' p : ℤ × ℤ, 1 / 2 * Real.log (1 -
        Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + (2 * Real.pi * p.1 / L) ^ 2 + (2 * Real.pi * p.2 / L) ^ 2)))) =
      -(1 / L ^ 2) * ∑' p : ℤ × ℤ, roundPsi d (Real.sqrt (ξ ^ 2 + (2 * Real.pi / L * (p.1 : ℝ)) ^ 2 +
        (2 * Real.pi / L * (p.2 : ℝ)) ^ 2)) := by
    intro ξ
    have hp : ∀ p : ℤ × ℤ, 1 / 2 * Real.log (1 -
        Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + (2 * Real.pi * p.1 / L) ^ 2 + (2 * Real.pi * p.2 / L) ^ 2)))) =
        1 / 2 * -roundPsi d (Real.sqrt (ξ ^ 2 + (2 * Real.pi / L * (p.1 : ℝ)) ^ 2 + (2 * Real.pi / L * (p.2 : ℝ)) ^ 2)) := by
      intro p
      unfold roundPsi
      rw [neg_neg, show 2 * Real.pi * (p.1 : ℝ) / L = 2 * Real.pi / L * (p.1 : ℝ) by ring,
        show 2 * Real.pi * (p.2 : ℝ) / L = 2 * Real.pi / L * (p.2 : ℝ) by ring]
      ring_nf
    simp only [hp, tsum_mul_left, tsum_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp only [Function.comp_apply, hE, integral_const_mul]
  rw [frequency_cross_exchange d hd (2 * Real.pi / L) (div_pos (by positivity) hL)]
  have hp0 : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
