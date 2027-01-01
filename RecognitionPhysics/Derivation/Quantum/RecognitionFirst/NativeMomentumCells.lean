import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.SchwartzCentralDifference

noncomputable section
namespace RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
open MeasureTheory Filter
open scoped Topology

def cellCoeff (δ : ℝ) (q : ℤ) (f : ContinuumH) : ℂ := inner ℂ (stepCell δ q) f

theorem stepCell_ae (δ : ℝ) (q : ℤ) :
    (⇑(stepCell δ q)) =ᵐ[volume]
      (meshCell δ q).indicator (fun _ => (Real.sqrt δ : ℂ)⁻¹) :=
  indicatorConstLp_coeFn

theorem translation_zero (f : ContinuumH) : translation 0 f = f := by
  apply Lp.ext
  simpa only [sub_zero] using translation_ae 0 f

theorem translation_add (u v : ℝ) (f : ContinuumH) :
    translation u (translation v f) = translation (u + v) f := by
  apply Lp.ext
  have hp := (measurePreserving_sub_right volume u).quasiMeasurePreserving.ae_eq_comp
    (translation_ae v f)
  filter_upwards [translation_ae u (translation v f), translation_ae (u + v) f, hp] with x hu hv hp
  change (translation v f) (x - u) = f (x - u - v) at hp
  rw [hu, hv, hp]
  congr 1
  ring

theorem translation_stepCell (δ : ℝ) (q m : ℤ) :
    translation ((m : ℝ) * δ) (stepCell δ q) = stepCell δ (q + m) := by
  apply Lp.ext
  have hp := (measurePreserving_sub_right volume ((m : ℝ) * δ)).quasiMeasurePreserving.ae_eq_comp
    (stepCell_ae δ q)
  filter_upwards [translation_ae ((m : ℝ) * δ) (stepCell δ q),
    stepCell_ae δ (q + m), hp] with x ht hs hp
  change (stepCell δ q) (x - (m : ℝ) * δ) = _ at hp
  rw [ht, hs, hp]
  simp only [Function.comp_def]
  have he : x - (m : ℝ) * δ ∈ meshCell δ q ↔ x ∈ meshCell δ (q + m) := by
    simp only [meshCell, Set.mem_Ico, Int.cast_add]
    constructor <;> intro h <;> constructor <;> nlinarith [h.1, h.2]
  by_cases hx : x ∈ meshCell δ (q + m)
  · rw [Set.indicator_of_mem (he.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (fun h => hx (he.mp h)), Set.indicator_of_notMem hx]

theorem finiteInclusion_single (N : ℕ) [NeZero N] (k : ZMod N) :
    finiteInclusion N (EuclideanSpace.single k (1 : ℂ)) = stepCell (weylMesh N) (centerRep k) := by
  change finiteL2 N (Pi.single k (1 : ℂ)) = _
  simp [finiteL2]

theorem finiteInclusion_adjoint_coeff (N : ℕ) [NeZero N] (f : ContinuumH) (k : ZMod N) :
    ((finiteInclusion N).adjoint f) k = cellCoeff (weylMesh N) (centerRep k) f := by
  have h := (finiteInclusion N).adjoint_inner_right (EuclideanSpace.single k (1 : ℂ)) f
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul,
    finiteInclusion_single, cellCoeff] using h

theorem cellCoeff_translation (δ : ℝ) (q m : ℤ) (f : ContinuumH) :
    cellCoeff δ q (translation ((m : ℝ) * δ) f) = cellCoeff δ (q - m) f := by
  unfold cellCoeff
  rw [← (translation (-((m : ℝ) * δ))).inner_map_map,
    translation_add, neg_add_cancel, translation_zero]
  have he : -((m : ℝ) * δ) = ((-m : ℤ) : ℝ) * δ := by push_cast; ring
  rw [he, translation_stepCell, ← sub_eq_add_neg]

theorem cellCoeff_centralDifference (δ : ℝ) (q : ℤ) (f : ContinuumH) :
    cellCoeff δ q (centralDifference δ f) =
      (((2 * δ)⁻¹ : ℝ) : ℂ) * (cellCoeff δ (q + 1) f - cellCoeff δ (q - 1) f) := by
  change inner ℂ (stepCell δ q) ((((2 * δ)⁻¹ : ℝ) : ℂ) •
    (translation (-δ) f - translation δ f)) = _
  rw [inner_smul_right, inner_sub_right]
  change _ * (cellCoeff δ q (translation (-δ) f) - cellCoeff δ q (translation δ f)) = _
  have hminus : cellCoeff δ q (translation (-δ) f) = cellCoeff δ (q + 1) f := by
    simpa using cellCoeff_translation δ q (-1) f
  have hplus : cellCoeff δ q (translation δ f) = cellCoeff δ (q - 1) f := by
    simpa using cellCoeff_translation δ q 1 f
  rw [hminus, hplus]

end RecognitionPhysics.Quantum.RecognitionFirst.LocalizedWeylRefinement
