import RecognitionPhysics.Derivation.Foundation.HylleraasOuter

namespace RecognitionPhysics.Derivation.Foundation.HylleraasSix

open MeasureTheory Set HylleraasPlanar HylleraasSpatial HylleraasOuter AtomicForms

noncomputable section

def pos1 (z : Space 6) : Space 3 := WithLp.toLp 2 fun i : Fin 3 => z (Fin.castAdd 3 i)

def pos2 (z : Space 6) : Space 3 := WithLp.toLp 2 fun i : Fin 3 => z (Fin.natAdd 3 i)

theorem split_measurePreserving :
    MeasurePreserving (fun z : Space 6 => (pos1 z, pos2 z)) := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 6)
  have h2 := volume_measurePreserving_piCongrLeft (fun _ : Fin 3 ⊕ Fin 3 => ℝ) finSumFinEquiv.symm
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 3 ⊕ Fin 3 => ℝ)
  have h4 := (PiLp.volume_preserving_toLp (Fin 3)).prod (PiLp.volume_preserving_toLp (Fin 3))
  have h := h4.comp (h3.comp (h2.comp h1))
  convert h using 1
  funext z
  simp only [Function.comp_apply]
  refine Prod.ext ?_ ?_
  · simp only [pos1, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm, finSumFinEquiv_apply_left]
    rfl
  · simp only [pos2, MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, MeasurableEquiv.coe_piCongrLeft,
      Equiv.piCongrLeft_apply_eq_cast, cast_eq, Equiv.symm_symm, finSumFinEquiv_apply_right]
    rfl

theorem r1_eq (z : Space 6) : r1 z = ‖pos1 z‖ := by
  rw [r1, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [pos1, Real.norm_eq_abs, sq_abs]
  rfl

theorem r2_eq (z : Space 6) : r2 z = ‖pos2 z‖ := by
  rw [r2, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [pos2, Real.norm_eq_abs, sq_abs]
  rfl

theorem r12_eq (z : Space 6) : r12 z = ‖pos1 z - pos2 z‖ := by
  rw [r12, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp only [pos1, pos2, Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rfl

theorem lintegral_split (H : Space 3 × Space 3 → ENNReal) (hH : Measurable H) :
    ∫⁻ z : Space 6, H (pos1 z, pos2 z) = ∫⁻ x : Space 3, ∫⁻ y : Space 3, H (x, y) := by
  rw [split_measurePreserving.lintegral_comp hH, Measure.volume_eq_prod,
    lintegral_prod _ hH.aemeasurable]

theorem hylleraas_integral (F : ℝ → ℝ → ℝ → ENNReal)
    (hF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    ∫⁻ z : Space 6, F (r1 z) (r2 z) (r12 z) =
      C₃ * ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a *
          ∫⁻ q in tri a, ENNReal.ofReal (q 0 * q 1) * F a (q 0) (q 1) := by
  have hH : Measurable fun p : Space 3 × Space 3 => F ‖p.1‖ ‖p.2‖ ‖p.1 - p.2‖ :=
    hF.comp (f := fun p : Space 3 × Space 3 => (‖p.1‖, ‖p.2‖, ‖p.1 - p.2‖)) (by fun_prop)
  have hpt : ∀ z : Space 6, F (r1 z) (r2 z) (r12 z) =
      (fun p : Space 3 × Space 3 => F ‖p.1‖ ‖p.2‖ ‖p.1 - p.2‖) (pos1 z, pos2 z) := by
    intro z
    simp only [r1_eq, r2_eq, r12_eq]
  rw [lintegral_congr hpt, lintegral_split _ hH, outer_hylleraas F hF]

end

end RecognitionPhysics.Derivation.Foundation.HylleraasSix
