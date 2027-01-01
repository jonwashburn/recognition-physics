import RecognitionPhysics.Derivation.Foundation.HylleraasIterated

namespace RecognitionPhysics.Derivation.Foundation.HylleraasSTU

open MeasureTheory Set

noncomputable section

theorem e3_measurePreserving :
    MeasurePreserving (fun x : Fin 3 → ℝ => (x 0, x 1, x 2)) := by
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := (MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)
  have h := h3.comp h2
  convert h using 1

theorem triple (H : ℝ × ℝ × ℝ → ENNReal) (hH : Measurable H) :
    ∫⁻ x : Fin 3 → ℝ, H (x 0, x 1, x 2) = ∫⁻ a, ∫⁻ b, ∫⁻ c, H (a, b, c) := by
  have h := e3_measurePreserving.lintegral_comp hH
  simp only at h
  rw [h, Measure.volume_eq_prod, lintegral_prod _ hH.aemeasurable]
  congr 1
  funext a
  have hm : Measurable fun y : ℝ × ℝ => H (a, y) := hH.comp (measurable_const.prodMk measurable_id)
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]

def Lmat : Matrix (Fin 3) (Fin 3) ℝ := !![1/2, 0, 1/2; 1/2, 0, -1/2; 0, 1, 0]

theorem Lmat_det : LinearMap.det (Matrix.toLin' Lmat) = 1 / 2 := by
  rw [LinearMap.det_toLin', Matrix.det_fin_three]
  simp [Lmat]
  norm_num

theorem Lmat_apply (y : Fin 3 → ℝ) :
    Matrix.toLin' Lmat y 0 = (y 0 + y 2) / 2 ∧ Matrix.toLin' Lmat y 1 = (y 0 - y 2) / 2 ∧
      Matrix.toLin' Lmat y 2 = y 1 := by
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Lmat]
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring

theorem lintegral_Lmat (G : (Fin 3 → ℝ) → ENNReal) (hG : Measurable G) :
    ∫⁻ x, G x = ENNReal.ofReal (1 / 2) * ∫⁻ y, G (Matrix.toLin' Lmat y) := by
  have hne : LinearMap.det (Matrix.toLin' Lmat) ≠ 0 := by rw [Lmat_det]; norm_num
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Fin 3 → ℝ)) hne
  have hLm : Measurable (Matrix.toLin' Lmat) :=
    (LinearMap.continuous_of_finiteDimensional (Matrix.toLin' Lmat)).measurable
  rw [← lintegral_map hG hLm, hmap, lintegral_smul_measure, Lmat_det, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

open Classical in

theorem nested (A : Set ℝ) (B : ℝ → Set ℝ) (C : ℝ → ℝ → Set ℝ) (hA : MeasurableSet A)
    (hB : ∀ a, MeasurableSet (B a)) (hC : ∀ a b, MeasurableSet (C a b)) (f : ℝ → ℝ → ℝ → ENNReal) :
    ∫⁻ a in A, ∫⁻ b in B a, ∫⁻ c in C a b, f a b c =
      ∫⁻ a, ∫⁻ b, ∫⁻ c, (if a ∈ A ∧ b ∈ B a ∧ c ∈ C a b then f a b c else 0) := by
  rw [← lintegral_indicator hA]
  congr 1; funext a
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha, ← lintegral_indicator (hB a)]
    congr 1; funext b
    by_cases hb : b ∈ B a
    · rw [Set.indicator_of_mem hb, ← lintegral_indicator (hC a b)]
      congr 1; funext c
      by_cases hc : c ∈ C a b <;> simp [Set.indicator, ha, hb, hc]
    · rw [Set.indicator_of_notMem hb]; simp [ha, hb]
  · rw [Set.indicator_of_notMem ha]; simp [ha]

theorem domain_stu (F : ℝ → ℝ → ℝ → ENNReal)
    (hF : Measurable fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioo |a - b| (a + b), F a b c =
      ENNReal.ofReal (1 / 2) *
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioo 0 s, ∫⁻ t in Ioo (-u) u, F ((s + t) / 2) ((s - t) / 2) u := by
  set D : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.1 ∧ |p.1 - p.2.1| < p.2.2 ∧ p.2.2 < p.1 + p.2.1}
    with hD
  have hDm : MeasurableSet D := by
    have habs : Measurable fun p : ℝ × ℝ × ℝ => |p.1 - p.2.1| := by fun_prop
    have h1 : Measurable fun p : ℝ × ℝ × ℝ => p.1 := measurable_fst
    have h2 : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 := measurable_fst.comp measurable_snd
    have h3 : Measurable fun p : ℝ × ℝ × ℝ => p.2.2 := measurable_snd.comp measurable_snd
    have heq : D = {p : ℝ × ℝ × ℝ | (0 : ℝ) < p.1} ∩ {p | (0 : ℝ) < p.2.1} ∩
        {p | |p.1 - p.2.1| < p.2.2} ∩ {p | p.2.2 < p.1 + p.2.1} := by
      ext p; simp [hD, and_assoc]
    rw [heq]
    exact (((measurableSet_lt measurable_const h1).inter (measurableSet_lt measurable_const h2)).inter
      (measurableSet_lt habs h3)).inter (measurableSet_lt h3 (h1.add h2))
  set H : ℝ × ℝ × ℝ → ENNReal := D.indicator (fun p => F p.1 p.2.1 p.2.2) with hH
  have hHm : Measurable H := hF.indicator hDm

  have hL : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), ∫⁻ c in Ioo |a - b| (a + b), F a b c =
      ∫⁻ x : Fin 3 → ℝ, H (x 0, x 1, x 2) := by
    rw [triple H hHm, nested _ _ _ measurableSet_Ioi (fun _ => measurableSet_Ioi)
      (fun _ _ => measurableSet_Ioo)]
    congr 1; funext a; congr 1; funext b; congr 1; funext c
    by_cases hc : 0 < a ∧ 0 < b ∧ |a - b| < c ∧ c < a + b
    · rw [if_pos ⟨hc.1, hc.2.1, ⟨hc.2.2.1, hc.2.2.2⟩⟩, hH,
        Set.indicator_of_mem (show (a, b, c) ∈ D from hc)]
    · rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩), hH,
        Set.indicator_of_notMem (show (a, b, c) ∉ D from hc)]

  have hG : Measurable fun x : Fin 3 → ℝ => H (x 0, x 1, x 2) :=
    hHm.comp (f := fun x : Fin 3 → ℝ => (x 0, x 1, x 2)) (by fun_prop)
  rw [hL, lintegral_Lmat _ hG]
  congr 1
  have hK : Measurable fun p : ℝ × ℝ × ℝ => H ((p.1 + p.2.2) / 2, (p.1 - p.2.2) / 2, p.2.1) :=
    hHm.comp (f := fun p : ℝ × ℝ × ℝ => ((p.1 + p.2.2) / 2, (p.1 - p.2.2) / 2, p.2.1)) (by fun_prop)
  have hpt : ∀ y : Fin 3 → ℝ, H (Matrix.toLin' Lmat y 0, Matrix.toLin' Lmat y 1, Matrix.toLin' Lmat y 2) =
      (fun p : ℝ × ℝ × ℝ => H ((p.1 + p.2.2) / 2, (p.1 - p.2.2) / 2, p.2.1)) (y 0, y 1, y 2) := by
    intro y
    obtain ⟨e0, e1, e2⟩ := Lmat_apply y
    simp only [e0, e1, e2]
  rw [lintegral_congr hpt, triple _ hK, nested _ _ _ measurableSet_Ioi (fun _ => measurableSet_Ioo)
    (fun _ _ => measurableSet_Ioo)]
  congr 1; funext s; congr 1; funext u; congr 1; funext t
  have hiff : (0 < (s + t) / 2 ∧ 0 < (s - t) / 2 ∧ |(s + t) / 2 - (s - t) / 2| < u ∧
      u < (s + t) / 2 + (s - t) / 2) ↔ (s ∈ Ioi (0 : ℝ) ∧ u ∈ Ioo 0 s ∧ t ∈ Ioo (-u) u) := by
    have e1 : (s + t) / 2 - (s - t) / 2 = t := by ring
    have e2 : (s + t) / 2 + (s - t) / 2 = s := by ring
    rw [e1, e2, abs_lt]
    simp only [mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, ⟨h3, h4⟩, h5⟩
      exact ⟨by linarith, ⟨by linarith, h5⟩, ⟨h3, h4⟩⟩
    · rintro ⟨h1, ⟨h2, h5⟩, ⟨h3, h4⟩⟩
      exact ⟨by linarith, by linarith, ⟨h3, h4⟩, h5⟩
  by_cases hc : s ∈ Ioi (0 : ℝ) ∧ u ∈ Ioo 0 s ∧ t ∈ Ioo (-u) u
  · rw [if_pos hc, hH, Set.indicator_of_mem (show ((s + t) / 2, (s - t) / 2, u) ∈ D from hiff.mpr hc)]
  · rw [if_neg hc, hH,
      Set.indicator_of_notMem (show ((s + t) / 2, (s - t) / 2, u) ∉ D from fun h => hc (hiff.mp h))]

end

end RecognitionPhysics.Derivation.Foundation.HylleraasSTU
