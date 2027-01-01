import RecognitionPhysics.Derivation.Foundation.HylleraasEnergy

namespace RecognitionPhysics.Derivation.Foundation.HylleraasIterated

open MeasureTheory Set HylleraasPlanar HylleraasOuter HylleraasEnergy

noncomputable section

theorem tri_measurable (a : ℝ) : MeasurableSet (tri a) := by
  have h0 : Measurable fun q : Fin 2 → ℝ => q 0 := measurable_pi_apply 0
  have h1 : Measurable fun q : Fin 2 → ℝ => q 1 := measurable_pi_apply 1
  have habs : Measurable fun q : Fin 2 → ℝ => |a - q 0| :=
    ((continuous_const.sub (continuous_apply 0)).abs).measurable
  have hadd : Measurable fun q : Fin 2 → ℝ => a + q 0 :=
    (continuous_const.add (continuous_apply 0)).measurable
  have heq : tri a = {q : Fin 2 → ℝ | (0 : ℝ) < q 0} ∩ {q | |a - q 0| < q 1} ∩ {q | q 1 < a + q 0} := by
    ext q; simp [tri, and_assoc]
  rw [heq]
  exact ((measurableSet_lt measurable_const h0).inter (measurableSet_lt habs h1)).inter
    (measurableSet_lt h1 hadd)

theorem tri_lintegral (a : ℝ) (G : (Fin 2 → ℝ) → ENNReal) (hG : Measurable G) :
    ∫⁻ q in tri a, G q = ∫⁻ b in Ioi 0, ∫⁻ c in Ioo |a - b| (a + b), G ![b, c] := by
  rw [← lintegral_indicator (tri_measurable a)]
  have hvec : Measurable fun z : ℝ × ℝ => ![z.1, z.2] := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i <;> (try simp) <;> fun_prop
  set S : Set (ℝ × ℝ) := {z | 0 < z.1 ∧ |a - z.1| < z.2 ∧ z.2 < a + z.1} with hS
  have hSm : MeasurableSet S := by
    have habs : Measurable fun z : ℝ × ℝ => |a - z.1| :=
      ((continuous_const.sub continuous_fst).abs).measurable
    have hadd : Measurable fun z : ℝ × ℝ => a + z.1 := (continuous_const.add continuous_fst).measurable
    have heq : S = {z : ℝ × ℝ | (0 : ℝ) < z.1} ∩ {z | |a - z.1| < z.2} ∩ {z | z.2 < a + z.1} := by
      ext z; simp [hS, and_assoc]
    rw [heq]
    exact ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt habs measurable_snd)).inter (measurableSet_lt measurable_snd hadd)
  set g : ℝ × ℝ → ENNReal := S.indicator (fun z => G ![z.1, z.2]) with hg
  have hgm : Measurable g := (hG.comp hvec).indicator hSm
  have hpt : ∀ q : Fin 2 → ℝ, (tri a).indicator G q = g (MeasurableEquiv.finTwoArrow q) := by
    intro q
    have hq : ![q 0, q 1] = q := by
      funext i; fin_cases i <;> rfl
    show (tri a).indicator G q = g (q 0, q 1)
    by_cases hP : 0 < q 0 ∧ |a - q 0| < q 1 ∧ q 1 < a + q 0
    · simp only [hg, Set.indicator, tri, hS, mem_setOf_eq, hq, hP, if_true]
    · simp only [hg, Set.indicator, tri, hS, mem_setOf_eq, hq, hP, if_false]
  rw [lintegral_congr hpt, (volume_preserving_finTwoArrow ℝ).lintegral_comp hgm,
    Measure.volume_eq_prod, lintegral_prod _ hgm.aemeasurable,
    ← lintegral_indicator measurableSet_Ioi]
  congr 1
  funext b
  by_cases hb : 0 < b
  · rw [Set.indicator_of_mem (show b ∈ Ioi (0 : ℝ) from hb), ← lintegral_indicator measurableSet_Ioo]
    congr 1
    funext c
    simp only [hg, Set.indicator, hS, mem_setOf_eq, mem_Ioo, hb, true_and]
  · rw [Set.indicator_of_notMem (show b ∉ Ioi (0 : ℝ) from hb)]
    have : ∀ c, g (b, c) = 0 := fun c => by
      simp only [hg, Set.indicator, hS, mem_setOf_eq, hb, false_and, if_false]
    simp [this]

theorem reduced_iterated (F : ℝ → ℝ → ℝ → ENNReal)
    (hF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    reduced F = C₃ * ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a *
        ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioo |a - b| (a + b),
          ENNReal.ofReal (b * c) * F a b c := by
  unfold reduced
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a _
  have hGa : Measurable fun q : Fin 2 → ℝ => ENNReal.ofReal (q 0 * q 1) * F a (q 0) (q 1) :=
    (ENNReal.measurable_ofReal.comp ((measurable_pi_apply 0).mul (measurable_pi_apply 1))).mul
      (hF.comp (f := fun q : Fin 2 → ℝ => (a, q 0, q 1)) (by fun_prop))
  beta_reduce
  rw [tri_lintegral a _ hGa]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

end

end RecognitionPhysics.Derivation.Foundation.HylleraasIterated
