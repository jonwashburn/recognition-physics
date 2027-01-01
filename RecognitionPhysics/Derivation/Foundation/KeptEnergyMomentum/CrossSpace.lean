import Mathlib
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.CrossModes
import RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum.PlateSpace

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum

open MeasureTheory Set Filter Topology

noncomputable section

def spaceEquiv : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow)

theorem spaceEquiv_mp : MeasurePreserving spaceEquiv volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).trans
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ))

theorem spaceEquiv_norm (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    g (Real.sqrt ((spaceEquiv x).1 ^ 2 + (spaceEquiv x).2.1 ^ 2 + (spaceEquiv x).2.2 ^ 2)) = g ‖x‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

theorem space_split (g : ℝ → ℝ) (hg : IntegrableOn (fun r => r ^ 2 * g r) (Ioi 0)) :
    ∫ x : EuclideanSpace ℝ (Fin 3), g ‖x‖ = ∫ ξ : ℝ, ∫ k : ℝ × ℝ, g (Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2)) := by
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by rw [finrank_euclideanSpace, Fintype.card_fin]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) => g ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume (f := g), hd]
    simpa only [show (3 : ℕ) - 1 = 2 by norm_num, smul_eq_mul] using hg
  have hint' : Integrable (fun p : ℝ × (ℝ × ℝ) => g (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) :=
    (spaceEquiv_mp.integrable_comp_emb spaceEquiv.measurableEmbedding).1
      (hint.congr (Eventually.of_forall (fun x => (spaceEquiv_norm g x).symm)))
  calc ∫ x : EuclideanSpace ℝ (Fin 3), g ‖x‖
      = ∫ x : EuclideanSpace ℝ (Fin 3), (fun p : ℝ × (ℝ × ℝ) => g (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))) (spaceEquiv x) :=
        integral_congr_ae (Eventually.of_forall (fun x => (spaceEquiv_norm g x).symm))
    _ = ∫ p : ℝ × (ℝ × ℝ), g (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) :=
        spaceEquiv_mp.integral_comp' (fun p : ℝ × (ℝ × ℝ) => g (Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)))
    _ = ∫ ξ : ℝ, ∫ k : ℝ × ℝ, g (Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2)) := integral_prod _ hint'

theorem neg_log_one_sub_exp_le (x : ℝ) (hx : 0 < x) :
    -Real.log (1 - Real.exp (-x)) ≤ Real.exp (-x) * (1 + 1 / x) := by
  have hy0 : 0 < Real.exp (-x) := Real.exp_pos _
  have hy1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - Real.exp (-x) by linarith)
  have hk : (x + 1) * Real.exp (-x) ≤ 1 := by
    have h1 := Real.add_one_le_exp x
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have hne : 1 - Real.exp (-x) ≠ 0 := (show (0 : ℝ) < 1 - Real.exp (-x) by linarith).ne'
  have h3 : (1 - Real.exp (-x))⁻¹ - 1 ≤ Real.exp (-x) * (1 + 1 / x) := by
    rw [show (1 - Real.exp (-x))⁻¹ - 1 = Real.exp (-x) / (1 - Real.exp (-x)) by field_simp; ring,
      div_le_iff₀ (by linarith)]
    rw [show Real.exp (-x) * (1 + 1 / x) * (1 - Real.exp (-x)) =
      Real.exp (-x) * (((x + 1) * (1 - Real.exp (-x))) / x) by field_simp]
    rw [mul_div_assoc']
    rw [le_div_iff₀ hx]
    nlinarith [mul_le_mul_of_nonneg_left hk hy0.le]
  linarith

theorem plate_log_integrable (d : ℝ) (hd : 0 < d) :
    IntegrableOn (fun r => r ^ 2 * Real.log (1 - Real.exp (-(2 * r * d)))) (Ioi 0) := by
  have hA : IntegrableOn (fun r : ℝ => r ^ 2 * Real.exp (-(2 * d) * r)) (Ioi 0) := by
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (b := 2 * d) (by norm_num) le_rfl
      (by linarith)).congr_fun (fun r hr => ?_) measurableSet_Ioi
    simp only [Real.rpow_one]
    rw [show (r : ℝ) ^ (2 : ℝ) = r ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast r 2]
  have hB : IntegrableOn (fun r : ℝ => Real.exp (-d * r)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 hd
  refine Integrable.mono' (hA.add (hB.div_const (2 * d ^ 2))) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (continuousOn_pow 2).mul (ContinuousOn.log (by fun_prop) (fun r hr => ?_))
    have hr0 : (0 : ℝ) < r := hr
    have : Real.exp (-(2 * r * d)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall (fun r hr => ?_))
    have hr0 : (0 : ℝ) < r := hr
    have hx : 0 < 2 * r * d := by positivity
    have hle := neg_log_one_sub_exp_le (2 * r * d) hx
    have hlog : Real.log (1 - Real.exp (-(2 * r * d))) ≤ 0 := by
      have : Real.exp (-(2 * r * d)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      exact Real.log_nonpos (by linarith [Real.exp_pos (-(2 * r * d))]) (by linarith [Real.exp_pos (-(2 * r * d))])
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) hlog)]
    have e1 : 0 < Real.exp (-d * r) := Real.exp_pos _
    have e2 : Real.exp (-(2 * r * d)) = Real.exp (-d * r) * Real.exp (-d * r) := by rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (-(2 * d) * r) = Real.exp (-(2 * r * d)) := by ring_nf
    have k := Real.add_one_le_exp (d * r)
    have e4 : Real.exp (-d * r) * Real.exp (d * r) = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have k1 : d * r * Real.exp (-d * r) ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right k e1.le]

    have k2 : r * Real.exp (-(2 * r * d)) ≤ Real.exp (-d * r) / d := by
      rw [e2, le_div_iff₀ hd]
      nlinarith [mul_le_mul_of_nonneg_right k1 e1.le]
    have k3 : r ^ 2 * (Real.exp (-(2 * r * d)) * (1 + 1 / (2 * r * d))) =
        r ^ 2 * Real.exp (-(2 * r * d)) + r * Real.exp (-(2 * r * d)) / (2 * d) := by
      field_simp
    have k4 : -(r ^ 2 * Real.log (1 - Real.exp (-(2 * r * d)))) ≤ r ^ 2 * (Real.exp (-(2 * r * d)) * (1 + 1 / (2 * r * d))) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg r)
    have k5 : r * Real.exp (-(2 * r * d)) / (2 * d) ≤ Real.exp (-d * r) / (2 * d ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right k2 (show (0 : ℝ) ≤ 2 * d ^ 2 by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ hd] at this
      nlinarith
    simp only [Pi.add_apply]
    rw [e3]
    linarith

def plateCross (d ξ : ℝ) : ℝ :=
  1 / (4 * Real.pi ^ 2) * ∫ k : ℝ × ℝ, Real.log (1 - Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2))))

theorem two_pol_sum (d ξ : ℝ) :
    ∑ σ : Fin 2, 1 / (4 * Real.pi ^ 2) * ∫ k : ℝ × ℝ, 1 / 2 * Real.log (1 - (fun _ : Fin 2 => (1 : ℝ)) σ *
      Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2)))) = plateCross d ξ := by
  simp only [one_mul, integral_const_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, plateCross]
  ring

theorem cross_modes_measure (d : ℝ) (hd : 0 < d) :
    (∀ ξ : ℝ, ξ ≠ 0 → Tendsto (fun L : ℝ => 1 / L ^ 2 * ∑ _σ : Fin 2, ∑' p : ℤ × ℤ, 1 / 2 * Real.log (1 -
        Real.exp (-(2 * d * Real.sqrt (ξ ^ 2 + (2 * Real.pi * p.1 / L) ^ 2 + (2 * Real.pi * p.2 / L) ^ 2))))) atTop
      (𝓝 (plateCross d ξ))) ∧
    1 / (2 * Real.pi) * ∫ ξ : ℝ, plateCross d ξ = -(Real.pi ^ 2 / (720 * d ^ 3)) := by
  refine ⟨fun ξ hξ => ?_, ?_⟩
  · have h := plates_two_polarizations (fun _ => 1) d ξ (fun _ => zero_le_one) (fun _ => le_rfl) hd hξ
    rw [two_pol_sum] at h
    simpa only [one_mul] using h
  · have hs : ∫ x : EuclideanSpace ℝ (Fin 3), Real.log (1 - Real.exp (-(2 * ‖x‖ * d))) =
        ∫ ξ : ℝ, ∫ k : ℝ × ℝ, Real.log (1 - Real.exp (-(2 * Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2) * d))) :=
      space_split (fun r => Real.log (1 - Real.exp (-(2 * r * d)))) (plate_log_integrable d hd)
    have hp := plate_energy_space d hd
    have hξ : ∫ ξ : ℝ, plateCross d ξ = 1 / (4 * Real.pi ^ 2) *
        ∫ ξ : ℝ, ∫ k : ℝ × ℝ, Real.log (1 - Real.exp (-(2 * Real.sqrt (ξ ^ 2 + k.1 ^ 2 + k.2 ^ 2) * d))) := by
      simp only [plateCross]
      rw [integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall (fun ξ => ?_))
      refine integral_congr_ae (Eventually.of_forall (fun k => ?_))
      simp only
      ring_nf
    rw [hξ, ← hs, ← hp.2, ← hp.1, ← mul_assoc]
    congr 1
    have hp0 : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring

end

end RecognitionPhysics.Derivation.Foundation.KeptEnergyMomentum
