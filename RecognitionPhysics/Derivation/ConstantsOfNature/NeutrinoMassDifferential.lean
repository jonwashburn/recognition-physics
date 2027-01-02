import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassRange

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassDifferential

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open NeutrinoGapRay NeutrinoMassRange

/-- Only directions that fix every zero coordinate are used below. -/
def slope (s : SquaredSpectrum) : SquaredSpectrum →ₗ[ℝ] ℝ where
  toFun d := ∑ i, d i / (2 * Real.sqrt (s i))
  map_add' := by
    intro a b
    simp only [Pi.add_apply, add_div, Finset.sum_add_distrib]
  map_smul' := by
    intro a b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_div_assoc]

theorem massSum_continuous : Continuous massSum := by
  unfold massSum masses
  fun_prop

theorem along_line (s d : SquaredSpectrum) (hz : ∀ i, s i = 0 → d i = 0) :
    HasDerivAt (fun r : ℝ => massSum (s + r • d)) (slope s d) 0 := by
  change HasDerivAt (fun r : ℝ => ∑ i, Real.sqrt (s i + r * d i))
    (∑ i, d i / (2 * Real.sqrt (s i))) 0
  apply HasDerivAt.fun_sum
  intro i _
  by_cases h : s i = 0
  · simp only [hz i h, mul_zero, add_zero, zero_div]
    exact hasDerivAt_const _ _
  · have hf : HasDerivAt (fun r : ℝ => s i + r * d i) (d i) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (d i)).const_add (s i))
    simpa using hf.sqrt (by simpa using h)

theorem root_strict {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hne : x ≠ y) :
    Real.sqrt y - Real.sqrt x < (y - x) / (2 * Real.sqrt x) := by
  have hr : Real.sqrt y ≠ Real.sqrt x := by
    intro he
    exact hne (by rw [← Real.sq_sqrt hx.le, ← Real.sq_sqrt hy, he])
  apply (lt_div_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos_of_pos hx))).mpr
  nlinarith only [Real.sq_sqrt hx.le, Real.sq_sqrt hy, sq_pos_of_ne_zero (sub_ne_zero.mpr hr)]

theorem strict_support {s t : SquaredSpectrum} (hs : ∀ i, 0 ≤ s i)
    (ht : ∀ i, 0 ≤ t i) (hz : ∀ i, s i = 0 → t i = 0) (hne : s ≠ t) :
    massSum t - massSum s < slope s (t - s) := by
  have h (i : Fin 3) (hi : s i ≠ t i) :
      Real.sqrt (t i) - Real.sqrt (s i) < (t i - s i) / (2 * Real.sqrt (s i)) := by
    have hp : 0 < s i := lt_of_le_of_ne (hs i)
      (fun he => hi (he.symm.trans (hz i he.symm).symm))
    exact root_strict hp (ht i) hi
  change (∑ i, Real.sqrt (t i)) - (∑ i, Real.sqrt (s i)) <
    ∑ i, (t i - s i) / (2 * Real.sqrt (s i))
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_lt_sum ?_ ?_
  · intro i _
    by_cases he : s i = t i
    · simp [he]
    · exact (h i he).le
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ _, h i hi⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoMassDifferential
