import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeSquareRootError
noncomputable section
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

theorem norm_le_of_selfadjoint_bounds {a : A} (ha : IsSelfAdjoint a) {r : ℝ}
    (hr : 0 ≤ r) (hl : -(algebraMap ℝ A r) ≤ a) (hu : a ≤ algebraMap ℝ A r) :
    ‖a‖ ≤ r := by
  obtain hs | hn := subsingleton_or_nontrivial A
  · simpa only [Subsingleton.elim a 0, norm_zero] using hr
  · rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum ha with h | h
    · exact (le_algebraMap_iff_spectrum_le ha).mp hu _ h
    · have hl' : algebraMap ℝ A (-r) ≤ a := by simpa only [map_neg] using hl
      have hn := (algebraMap_le_iff_le_spectrum ha).mp hl' _ h
      linarith

theorem sqrt_le_add_sqrt_scalar {a b : A} (hb : 0 ≤ b) {d : ℝ} (hd : 0 ≤ d)
    (hab : a ≤ b + d • (1 : A)) :
    CFC.sqrt a ≤ CFC.sqrt b + Real.sqrt d • (1 : A) := by
  let s : A := CFC.sqrt b
  let r : ℝ := Real.sqrt d
  have hs : 0 ≤ s := CFC.sqrt_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r * r = d := Real.mul_self_sqrt hd
  have hs2 : s * s = b := CFC.sqrt_mul_sqrt_self b hb
  have hexpand : (s + r • (1 : A)) ^ 2 =
      (b + d • (1 : A)) + (r • s + r • s) := by
    rw [pow_two]
    simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
      smul_add, smul_smul, hs2, hr2]
    abel
  have hsq : a ≤ (s + r • (1 : A)) ^ 2 := by
    rw [hexpand]
    exact hab.trans (le_add_of_nonneg_right (add_nonneg (smul_nonneg hr hs) (smul_nonneg hr hs)))
  have hpos : 0 ≤ s + r • (1 : A) := add_nonneg hs (smul_nonneg hr zero_le_one)
  simpa only [CFC.sqrt_sq _ hpos] using CFC.sqrt_le_sqrt a ((s + r • (1 : A)) ^ 2) hsq

theorem sqrt_sub_norm_le (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖CFC.sqrt a - CFC.sqrt b‖ ≤ Real.sqrt ‖a - b‖ := by
  have hab : a ≤ b + ‖a - b‖ • (1 : A) := by
    have h := (ha.isSelfAdjoint.sub hb.isSelfAdjoint).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at h
    simpa only [add_comm] using (sub_le_iff_le_add.mp h)
  have hba : b ≤ a + ‖a - b‖ • (1 : A) := by
    have h := (hb.isSelfAdjoint.sub ha.isSelfAdjoint).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one, norm_sub_rev] at h
    simpa only [add_comm] using (sub_le_iff_le_add.mp h)
  have hu := sqrt_le_add_sqrt_scalar hb (norm_nonneg (a-b)) hab
  have hl := sqrt_le_add_sqrt_scalar ha (norm_nonneg (a-b)) hba
  apply norm_le_of_selfadjoint_bounds
    ((CFC.sqrt_nonneg a).isSelfAdjoint.sub (CFC.sqrt_nonneg b).isSelfAdjoint)
    (Real.sqrt_nonneg _)
  · rw [Algebra.algebraMap_eq_smul_one, neg_le_sub_iff_le_add]
    simpa only [add_comm] using hl
  · rw [Algebra.algebraMap_eq_smul_one, sub_le_iff_le_add]
    simpa only [add_comm] using hu

theorem star_square_sub_norm_le (a b : A) :
    ‖star a * a - star b * b‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  have hid : star a * a - star b * b =
      star a * (a-b) + (star a-star b) * b := by noncomm_ring
  rw [hid]
  calc
    _ ≤ ‖star a * (a-b)‖ + ‖(star a-star b) * b‖ := norm_add_le _ _
    _ ≤ ‖star a‖ * ‖a-b‖ + ‖star a-star b‖ * ‖b‖ :=
      add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = _ := by rw [norm_star, ← star_sub, norm_star]; ring

theorem absolute_sub_norm_le (a b : A) :
    ‖CFC.abs a - CFC.abs b‖ ≤ Real.sqrt ((‖a‖ + ‖b‖) * ‖a-b‖) := by
  exact (sqrt_sub_norm_le (star a*a) (star b*b)
    (star_mul_self_nonneg a) (star_mul_self_nonneg b)).trans
      (Real.sqrt_le_sqrt (star_square_sub_norm_le a b))

theorem absolute_error_of_norm_error {a b : A} {amax e : ℝ}
    (hb : ‖b‖ ≤ amax) (he : ‖a-b‖ ≤ e) :
    ‖CFC.abs a - CFC.abs b‖ ≤ Real.sqrt ((2*amax+e)*e) := by
  have ha : ‖a‖ ≤ amax + e := by
    calc
      _ ≤ ‖b‖ + ‖a-b‖ := by
        simpa only [add_sub_cancel] using (norm_add_le b (a-b))
      _ ≤ _ := add_le_add hb he
  apply (absolute_sub_norm_le a b).trans
  apply Real.sqrt_le_sqrt
  apply mul_le_mul (show ‖a‖ + ‖b‖ ≤ 2*amax+e by linarith) he (norm_nonneg _)
  linarith [norm_nonneg a, norm_nonneg b]

end
end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeSquareRootError
