import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.CrossLimit

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open MeasureTheory Set Filter Topology

noncomputable section

def kSlice (d ξ : ℝ) (k : ℝ × ℝ) : ℝ := roundPsi d (Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2))

theorem plane_ae_ne_zero : ∀ᵐ k : ℝ × ℝ, k ≠ 0 := by
  rw [ae_iff]
  simp

theorem kSlice_integrable (d ξ : ℝ) (hd : 0 < d) : Integrable (kSlice d ξ) := by
  refine Integrable.mono' (plane_psi_integrable d hd)
    ((roundPsi_measurable d).comp (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [plane_ae_ne_zero] with k hk
  have hpos : 0 < k.1 ^ 2 + k.2 ^ 2 := by
    rcases k with ⟨a, b⟩
    by_contra hneg
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (by simp [ha, hb])
  have h1 : 0 < Real.sqrt (k.1 ^ 2 + k.2 ^ 2) := Real.sqrt_pos.2 hpos
  have h2 : Real.sqrt (k.1 ^ 2 + k.2 ^ 2) ≤ Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ξ])
  unfold kSlice
  rw [Real.norm_of_nonneg (roundPsi_nonneg d _ hd (Real.sqrt_nonneg _))]
  exact roundPsi_anti d hd h1 (lt_of_lt_of_le h1 h2) h2

theorem neg_cross_eq (d ξ : ℝ) : -plateCross d ξ = 1 / (4 * Real.pi ^ 2) * ∫ k : ℝ × ℝ, kSlice d ξ k := by
  unfold plateCross kSlice roundPsi
  rw [integral_neg, ← neg_mul_eq_mul_neg]
  congr 2
  refine integral_congr_ae (Eventually.of_forall (fun k => ?_))
  simp only
  ring_nf

theorem cross_even (d ξ : ℝ) : plateCross d |ξ| = plateCross d ξ := by
  unfold plateCross
  simp only [sq_abs]

theorem cross_nonneg (d ξ : ℝ) (hd : 0 < d) : 0 ≤ -plateCross d ξ := by
  rw [neg_cross_eq]
  have := Real.pi_pos
  exact mul_nonneg (by positivity) (integral_nonneg (fun k => roundPsi_nonneg d _ hd (Real.sqrt_nonneg _)))

theorem cross_anti (d : ℝ) (hd : 0 < d) : AntitoneOn (fun ξ => -plateCross d ξ) (Ici 0) := by
  intro ξ hξ ξ' hξ' hle
  have hξ0 : (0 : ℝ) ≤ ξ := hξ
  simp only [neg_cross_eq]
  have := Real.pi_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_ae (kSlice_integrable d ξ' hd) (kSlice_integrable d ξ hd) ?_
  filter_upwards [plane_ae_ne_zero] with k hk
  have hpos : 0 < k.1 ^ 2 + k.2 ^ 2 := by
    rcases k with ⟨a, b⟩
    by_contra hneg
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hk (by simp [ha, hb])
  have h1 : 0 < Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2) := Real.sqrt_pos.2 (by nlinarith [sq_nonneg ξ])
  have h2 : Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2) ≤ Real.sqrt (ξ' ^ 2 + k.1 ^ 2 + k.2 ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  exact roundPsi_anti d hd h1 (lt_of_lt_of_le h1 h2) h2

theorem cross_integrable (d : ℝ) (hd : 0 < d) : Integrable (fun ξ => -plateCross d ξ) := by
  have hG := space_integrable (roundPsi d) (roundPsi_r2_integrable d hd)
  have h := (hG.integral_prod_left).const_mul (1 / (4 * Real.pi ^ 2))
  refine h.congr (Eventually.of_forall (fun ξ => ?_))
  simp only
  rw [neg_cross_eq]
  rfl

theorem ring_temperature (d T : ℝ) (hd : 0 < d) (hT : 0 < T) :
    Summable (fun m : ℤ => plateCross d (2 * Real.pi * T * m)) ∧
      |T * ∑' m : ℤ, plateCross d (2 * Real.pi * T * m) - -(Real.pi ^ 2 / (720 * d ^ 3))| ≤ T * -plateCross d 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hh : 0 < 2 * Real.pi * T := by positivity
  obtain ⟨hs, hb⟩ := line_bounds (fun ξ => -plateCross d ξ) (cross_anti d hd) (fun ξ _ => cross_nonneg d ξ hd)
    (cross_integrable d hd).integrableOn (2 * Real.pi * T) hh
  have he : ∀ m : ℤ, -plateCross d |2 * Real.pi * T * (m : ℝ)| = -plateCross d (2 * Real.pi * T * m) := fun m => by
    rw [cross_even]
  simp only [he] at hs hb
  have hsum : Summable (fun m : ℤ => plateCross d (2 * Real.pi * T * m)) := by
    simpa using hs.neg
  refine ⟨hsum, ?_⟩

  have hfull := (cross_modes_measure d hd).2
  have hhalf : 2 * ∫ x in Ioi (0 : ℝ), -plateCross d x = 2 * Real.pi * (Real.pi ^ 2 / (720 * d ^ 3)) := by
    have h1 := integral_comp_abs (f := fun ξ => -plateCross d ξ)
    simp only [cross_even] at h1
    rw [← h1, integral_neg]
    have hne : (2 * Real.pi) ≠ 0 := by positivity
    field_simp at hfull ⊢
    linarith
  rw [hhalf, tsum_neg] at hb
  rw [abs_le] at hb ⊢
  have hT2 : 0 < 2 * Real.pi := by positivity
  constructor
  · have := hb.1
    nlinarith
  · have := hb.2
    nlinarith

def zmTerm (d : ℝ) (n : ℕ) (r : ℝ) : ℝ := r * Real.exp (-((2 * d * ((n : ℝ) + 1)) * r)) / ((n : ℝ) + 1)

theorem zm_series (d r : ℝ) (hd : 0 < d) (hr : 0 < r) :
    HasSum (fun n : ℕ => zmTerm d n r) (-(r * Real.log (1 - Real.exp (-(2 * r * d))))) := by
  have hx0 : 0 < Real.exp (-(2 * r * d)) := Real.exp_pos _
  have hx1 : Real.exp (-(2 * r * d)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have h := (Real.hasSum_pow_div_log_of_abs_lt_one (x := Real.exp (-(2 * r * d)))
    (by rw [abs_of_pos hx0]; exact hx1)).mul_left r
  rw [show r * -Real.log (1 - Real.exp (-(2 * r * d))) = -(r * Real.log (1 - Real.exp (-(2 * r * d)))) by ring] at h
  refine h.congr_fun (fun n => ?_)
  unfold zmTerm
  have e : Real.exp (-(2 * r * d)) ^ (n + 1) = Real.exp (-((2 * d * ((n : ℝ) + 1)) * r)) := by
    rw [← Real.exp_nat_mul, Nat.cast_succ]
    congr 1
    ring
  rw [e]
  ring

theorem zm_term_nonneg (d : ℝ) (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : 0 ≤ zmTerm d n r := by
  unfold zmTerm
  positivity

theorem zm_term_integral (d : ℝ) (hd : 0 < d) (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), zmTerm d n r = 1 / (4 * d ^ 2 * ((n : ℝ) + 1) ^ 3) := by
  have hb : 0 < 2 * d * ((n : ℝ) + 1) := by positivity
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := 2 * d * ((n : ℝ) + 1)) (by norm_num) hb
  have hG : Real.Gamma 2 = 1 := Real.Gamma_two
  have h2 : ∫ r in Ioi (0 : ℝ), zmTerm d n r =
      (∫ t in Ioi (0 : ℝ), t ^ ((2 : ℝ) - 1) * Real.exp (-((2 * d * ((n : ℝ) + 1)) * t))) / ((n : ℝ) + 1) := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
    unfold zmTerm
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  rw [h2, hg, hG, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp
  ring

theorem zm_term_integrable (d : ℝ) (hd : 0 < d) (n : ℕ) : IntegrableOn (zmTerm d n) (Ioi (0 : ℝ)) := by
  by_contra h
  have h0 := integral_undef h
  rw [zm_term_integral d hd n] at h0
  have : 0 < 1 / (4 * d ^ 2 * ((n : ℝ) + 1) ^ 3) := by positivity
  linarith

theorem zeta_three_summable : Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 3)) := by
  have h := Real.summable_one_div_nat_pow.2 (show 1 < 3 by norm_num)
  have h2 := (summable_nat_add_iff 1).2 h
  simpa using h2

theorem zero_mode_value (d : ℝ) (hd : 0 < d) :
    -plateCross d 0 = (∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 3)) / (8 * Real.pi * d ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hr : ∫ r in Ioi (0 : ℝ), r * Real.log (1 - Real.exp (-(2 * d * r))) =
      -((∑' n : ℕ, 1 / (((n : ℝ) + 1) ^ 3)) / (4 * d ^ 2)) := by
    have h1 : ∫ r in Ioi (0 : ℝ), r * Real.log (1 - Real.exp (-(2 * d * r))) =
        ∫ r in Ioi (0 : ℝ), -(∑' n : ℕ, zmTerm d n r) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun r hr => ?_)
      rw [(zm_series d r hd hr).tsum_eq, neg_neg]
      ring_nf
    have e : (fun n : ℕ => ∫ r in Ioi (0 : ℝ), zmTerm d n r) =
        fun n : ℕ => (1 / (4 * d ^ 2)) * (1 / (((n : ℝ) + 1) ^ 3)) := by
      funext n
      rw [zm_term_integral d hd n]
      field_simp
    have hsum : Summable (fun n : ℕ => ∫ r in Ioi (0 : ℝ), ‖zmTerm d n r‖) := by
      have e2 : (fun n : ℕ => ∫ r in Ioi (0 : ℝ), ‖zmTerm d n r‖) = fun n : ℕ => ∫ r in Ioi (0 : ℝ), zmTerm d n r := by
        funext n
        exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => Real.norm_of_nonneg (zm_term_nonneg d n r (le_of_lt hr)))
      rw [e2, e]
      exact zeta_three_summable.mul_left _
    have h2 := integral_tsum_of_summable_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
      (fun n => zm_term_integrable d hd n) hsum
    rw [h1, integral_neg, ← h2, e, tsum_mul_left]
    field_simp
  have hp := plane_radial (fun r => Real.log (1 - Real.exp (-(2 * d * r))))
  unfold plateCross
  have e0 : ∀ k : ℝ × ℝ, Real.log (1 - Real.exp (-(2 * d * Real.sqrt (0 ^ 2 + k.1 ^ 2 + k.2 ^ 2)))) =
      Real.log (1 - Real.exp (-(2 * d * Real.sqrt (k.1 ^ 2 + k.2 ^ 2)))) := fun k => by
    rw [show (0 : ℝ) ^ 2 + k.1 ^ 2 + k.2 ^ 2 = k.1 ^ 2 + k.2 ^ 2 by ring]
  simp only [e0]
  rw [hp, hr]
  field_simp
  ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
