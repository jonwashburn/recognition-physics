import RecognitionPhysics.Derivation.Foundation.HylleraasPlanar
import RecognitionPhysics.Derivation.Foundation.AtomicForms

namespace RecognitionPhysics.Derivation.Foundation.HylleraasSpatial

open MeasureTheory Set HylleraasPlanar AtomicForms

noncomputable section

theorem planar_lformula {a : ℝ} (ha : 0 < a) (G : (Fin 2 → ℝ) → ENNReal) :
    ∫⁻ q in tri a, ENNReal.ofReal (q 0 * q 1) * G q =
      ENNReal.ofReal a * ∫⁻ p in half, ENNReal.ofReal (p 1) * G (hylMap a p) := by
  rw [← hylMap_image ha, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume half_measurable
    (fun p hp => (hylMap_hasFDerivAt a hp).hasFDerivWithinAt) (hylMap_injOn ha)]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun half_measurable
  intro p hp
  have hr := r2_pos hp
  have hu := u_pos a hp
  have hp1 : 0 < p 1 := hp
  beta_reduce
  rw [hylMap_det a hp, hylMap_zero, hylMap_one, abs_of_pos (by positivity), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  have hsimp : a * p 1 / (√(p 0 ^ 2 + p 1 ^ 2) * √((a - p 0) ^ 2 + p 1 ^ 2)) *
      (√(p 0 ^ 2 + p 1 ^ 2) * √((a - p 0) ^ 2 + p 1 ^ 2)) = a * p 1 := by
    field_simp
  rw [hsimp, ENNReal.ofReal_mul ha.le, mul_assoc]

abbrev e₀ : Space 3 := EuclideanSpace.single 0 1

theorem norm_smul_e₀ (a : ℝ) (ha : 0 ≤ a) : ‖a • e₀‖ = a := by
  rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg ha]

theorem lintegral_rotate_to_axis (G : ℝ → ℝ → ENNReal) (x : Space 3) :
    ∫⁻ y, G ‖y‖ ‖x - y‖ = ∫⁻ y, G ‖y‖ ‖‖x‖ • e₀ - y‖ := by
  set v : Space 3 := ‖x‖ • e₀ with hv
  have hvx : ‖v‖ = ‖x‖ := norm_smul_e₀ ‖x‖ (norm_nonneg x)
  set R : Space 3 ≃ₗᵢ[ℝ] Space 3 := Submodule.reflection (ℝ ∙ (v - x))ᗮ with hR
  have hRv : R v = x := Submodule.reflection_sub hvx
  have hmp : MeasurePreserving R := R.measurePreserving
  have key := hmp.lintegral_comp_emb R.toHomeomorph.measurableEmbedding
    (fun y => G ‖y‖ ‖x - y‖)
  rw [← key]
  congr 1
  funext y
  simp only
  rw [R.norm_map, ← hRv, ← map_sub, R.norm_map]

theorem cyl_measurePreserving :
    MeasurePreserving (fun y : Space 3 => (y 0, (y 1, y 2))) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h := (h3.comp h2).comp h1
  convert h using 1

theorem norm_coords (y : Space 3) : ‖y‖ = √(y 0 ^ 2 + (y 1 ^ 2 + y 2 ^ 2)) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  ring_nf

theorem norm_axis_sub (a : ℝ) (y : Space 3) :
    ‖a • e₀ - y‖ = √((a - y 0) ^ 2 + (y 1 ^ 2 + y 2 ^ 2)) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul]
  simp
  ring_nf

theorem plane_radial (F : ℝ → ENNReal) (hF : Measurable F) :
    ∫⁻ w : ℝ × ℝ, F (√(w.1 ^ 2 + w.2 ^ 2)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi 0, ENNReal.ofReal r * F r := by
  rw [← lintegral_comp_polarCoord_symm]
  have hpt : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • F (√((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)) =
        ENNReal.ofReal p.1 * F p.1 := by
    intro p hp
    have hr : 0 < p.1 := hp.1
    simp only [polarCoord_symm_apply, smul_eq_mul]
    congr 2
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt]
  have hm : Measurable fun x : ℝ × ℝ => ENNReal.ofReal x.1 * F x.1 :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hF.comp measurable_fst)
  rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm,
    show Real.pi - -Real.pi = 2 * Real.pi by ring]

theorem space_cylinder (K : ℝ → ℝ → ENNReal) (hK : Measurable (Function.uncurry K)) :
    ∫⁻ y : Space 3, K (y 0) (√(y 1 ^ 2 + y 2 ^ 2)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ t, ∫⁻ r in Ioi 0, ENNReal.ofReal r * K t r := by
  have hf : Measurable fun z : ℝ × (ℝ × ℝ) => K z.1 (√(z.2.1 ^ 2 + z.2.2 ^ 2)) :=
    hK.comp (f := fun z : ℝ × (ℝ × ℝ) => (z.1, √(z.2.1 ^ 2 + z.2.2 ^ 2))) (by fun_prop)
  have h := cyl_measurePreserving.lintegral_comp hf
  simp only at h
  rw [h, Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
  dsimp only
  have hin : ∀ t, ∫⁻ w : ℝ × ℝ, K t (√(w.1 ^ 2 + w.2 ^ 2)) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi 0, ENNReal.ofReal r * K t r := fun t =>
    plane_radial (K t) (hK.comp (f := fun r : ℝ => (t, r)) (measurable_const.prodMk measurable_id))
  simp_rw [hin]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem half_lintegral (f : (Fin 2 → ℝ) → ENNReal) (hf : Measurable f) :
    ∫⁻ p in half, f p = ∫⁻ t, ∫⁻ r in Ioi 0, f ![t, r] := by
  rw [← lintegral_indicator half_measurable]
  have hvec : Measurable fun z : ℝ × ℝ => ![z.1, z.2] := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> (try simp) <;> fun_prop
  set g : ℝ × ℝ → ENNReal :=
    (Prod.snd ⁻¹' Ioi (0 : ℝ)).indicator (fun z => f ![z.1, z.2]) with hg
  have hgm : Measurable g := (hf.comp hvec).indicator (measurable_snd measurableSet_Ioi)
  have hpt : ∀ p : Fin 2 → ℝ, half.indicator f p = g (MeasurableEquiv.finTwoArrow p) := by
    intro p
    have hp : ![p 0, p 1] = p := by
      funext i; fin_cases i <;> rfl
    show half.indicator f p = g (p 0, p 1)
    simp only [hg, Set.indicator, half, mem_setOf_eq, mem_preimage, mem_Ioi, hp]
  rw [lintegral_congr hpt, (volume_preserving_finTwoArrow ℝ).lintegral_comp hgm,
    Measure.volume_eq_prod, lintegral_prod _ hgm.aemeasurable]
  congr 1
  funext t
  rw [← lintegral_indicator measurableSet_Ioi]
  congr 1

theorem inner_on_axis (G : ℝ → ℝ → ENNReal) (hG : Measurable (Function.uncurry G))
    {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a * ∫⁻ y : Space 3, G ‖y‖ ‖a • e₀ - y‖ =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ q in tri a, ENNReal.ofReal (q 0 * q 1) * G (q 0) (q 1) := by
  set K : ℝ → ℝ → ENNReal := fun t r => G (√(t ^ 2 + r ^ 2)) (√((a - t) ^ 2 + r ^ 2)) with hK
  have hKm : Measurable (Function.uncurry K) :=
    hG.comp (f := fun z : ℝ × ℝ => (√(z.1 ^ 2 + z.2 ^ 2), √((a - z.1) ^ 2 + z.2 ^ 2)))
      (by fun_prop)
  have hcoords : ∀ y : Space 3, G ‖y‖ ‖a • e₀ - y‖ = K (y 0) (√(y 1 ^ 2 + y 2 ^ 2)) := by
    intro y
    simp only [hK]
    rw [norm_coords, norm_axis_sub, Real.sq_sqrt (add_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2)))]
  have hGq : Measurable fun q : Fin 2 → ℝ => G (q 0) (q 1) :=
    hG.comp (f := fun q : Fin 2 → ℝ => (q 0, q 1)) (by fun_prop)
  have hhyl : Measurable (hylMap a) := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> simp [hylMap] <;> fun_prop
  have hint : Measurable fun p : Fin 2 → ℝ =>
      ENNReal.ofReal (p 1) * G (hylMap a p 0) (hylMap a p 1) := by
    have h2 : Measurable fun p : Fin 2 → ℝ => G (hylMap a p 0) (hylMap a p 1) := hGq.comp hhyl
    exact (ENNReal.measurable_ofReal.comp (measurable_pi_apply 1)).mul h2
  rw [lintegral_congr hcoords, space_cylinder K hKm,
    planar_lformula ha (fun q => G (q 0) (q 1)), half_lintegral _ hint]
  simp only [hK, hylMap, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem inner_hylleraas (G : ℝ → ℝ → ENNReal) (hG : Measurable (Function.uncurry G))
    {x : Space 3} (hx : x ≠ 0) :
    ENNReal.ofReal ‖x‖ * ∫⁻ y, G ‖y‖ ‖x - y‖ =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ q in tri ‖x‖, ENNReal.ofReal (q 0 * q 1) * G (q 0) (q 1) := by
  rw [lintegral_rotate_to_axis]
  exact inner_on_axis G hG (norm_pos_iff.mpr hx)

end

end RecognitionPhysics.Derivation.Foundation.HylleraasSpatial
