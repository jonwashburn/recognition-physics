import RecognitionPhysics.Geometry.CayleyMengerGram
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

namespace RecognitionPhysics.Geometry.CayleyMengerN

open Matrix MeasureTheory Set
open scoped ENNReal

noncomputable section

variable {n : ℕ}

/-- The nonnegative coordinate simplex cut out by a bound on the sum. -/
def coordinateSimplex (n : ℕ) (t : ℝ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ t}

private def sliced (n : ℕ) (t : ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  {z | z.1 ∈ Icc 0 t ∧ z.2 ∈ coordinateSimplex n (t - z.1)}

private theorem measurable_sliced (n : ℕ) (t : ℝ) : MeasurableSet (sliced n t) := by
  change MeasurableSet {z : ℝ × (Fin n → ℝ) | z.1 ∈ Icc 0 t ∧
    (∀ i, 0 ≤ z.2 i) ∧ ∑ i, z.2 i ≤ t - z.1}
  simp only [setOf_and, setOf_forall]
  refine (measurableSet_Icc.preimage measurable_fst).inter
    ((MeasurableSet.iInter fun i => ?_).inter ?_)
  · exact (isClosed_le continuous_const ((continuous_apply i).comp continuous_snd)).measurableSet
  · exact (isClosed_le (by fun_prop) (by fun_prop)).measurableSet

private theorem simplex_slice (n : ℕ) (t : ℝ) :
    volume (coordinateSimplex (n + 1) t) =
      ∫⁻ x in Icc 0 t, volume (coordinateSimplex n (t - x)) := by
  have h : coordinateSimplex (n + 1) t =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) ⁻¹' sliced n t := by
    ext z
    change ((∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ t) ↔
      z 0 ∈ Icc 0 t ∧ (∀ i : Fin n, 0 ≤ z i.succ) ∧ ∑ i : Fin n, z i.succ ≤ t - z 0
    rw [Fin.forall_fin_succ, Fin.sum_univ_succ, mem_Icc]
    constructor
    · rintro ⟨⟨h0, hz⟩, hs⟩
      exact ⟨⟨h0, le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hz i)) hs⟩,
        hz, le_sub_iff_add_le'.mpr hs⟩
    · rintro ⟨⟨h0, -⟩, hz, hs⟩
      exact ⟨⟨h0, hz⟩, le_sub_iff_add_le'.mp hs⟩
  rw [h, (volume_preserving_piFinSuccAbove _ _).measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_apply (measurable_sliced n t), ← lintegral_indicator measurableSet_Icc]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ Icc 0 t
  · rw [indicator_of_mem hx]
    exact congrArg volume (Set.ext fun y => and_iff_right hx)
  · rw [indicator_of_notMem hx]
    have he : Prod.mk x ⁻¹' sliced n t = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun _ hz => hx hz.1
    rw [he, measure_empty]

private theorem integral_slices (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Icc 0 t, (t - x) ^ n / (n.factorial : ℝ)) =
      t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [integral_div, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n) t, sub_self, sub_zero,
    integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, div_div]

/-- Slicing the simplex by its first coordinate gives the factorial normalization. -/
theorem volume_coordinateSimplex (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume (coordinateSimplex n t) = ENNReal.ofReal (t ^ n / (n.factorial : ℝ)) := by
  induction n generalizing t with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ), Measure.dirac_apply_of_mem]
    · simp
    · simp [coordinateSimplex, ht]
  | succ n ih =>
    rw [simplex_slice, ← integral_slices n ht, ofReal_integral_eq_lintegral_ofReal]
    · refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      exact ih (sub_nonneg.mpr hx.2)
    · exact Continuous.integrableOn_Icc (by fun_prop)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _) (by positivity)

variable (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n))

private def vertexMatrix (p : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin (n + 1)) ℝ := Matrix.of fun i j => p j i

private theorem hull_weights :
    WithLp.ofLp '' convexHull ℝ (range p) =
    (vertexMatrix p).toLin' '' stdSimplex ℝ (Fin (n + 1)) := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
  change L '' convexHull ℝ (range p) = _
  rw [← convexHull_rangle_single_eq_stdSimplex, LinearMap.image_convexHull,
    LinearMap.image_convexHull, ← Set.range_comp, ← Set.range_comp]
  congr 2
  funext j
  simp only [Function.comp_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one]
  rfl

private theorem weighted_edges (w : Fin (n + 1) → ℝ) (hw : ∑ i, w i = 1) :
    (vertexMatrix p).toLin' w =
      WithLp.ofLp (p 0) + (edgeMatrix p).toLin' (fun i => w i.succ) := by
  rw [Fin.sum_univ_succ] at hw
  funext i
  change (∑ j, p j i * w j) =
    p 0 i + ∑ j : Fin n, (p j.succ i - p 0 i) * w j.succ
  rw [Fin.sum_univ_succ]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [eq_sub_of_add_eq hw]
  ring

private theorem tail_simplex (n : ℕ) :
    (fun w : Fin (n + 1) → ℝ => fun i : Fin n => w i.succ) '' stdSimplex ℝ (Fin (n + 1)) =
      coordinateSimplex n 1 := by
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hs⟩, rfl⟩
    rw [Fin.sum_univ_succ] at hs
    exact ⟨fun i => hw i.succ, le_trans (le_add_of_nonneg_left (hw 0)) hs.le⟩
  · rintro ⟨hz, hs⟩
    refine ⟨Fin.cons (1 - ∑ i, z i) z, ⟨?_, ?_⟩, ?_⟩
    · rw [Fin.forall_fin_succ]
      exact ⟨sub_nonneg.mpr hs, fun i => by simpa using hz i⟩
    · rw [Fin.sum_univ_succ]
      simp
    · funext i
      simp

/-- In coordinates the convex hull is a translate of the linear image of
the coordinate simplex. The edge determinant may vanish. -/
theorem hull_coordinates :
    WithLp.ofLp '' convexHull ℝ (range p) =
      (fun z => WithLp.ofLp (p 0) + z) '' ((edgeMatrix p).toLin' '' coordinateSimplex n 1) := by
  rw [hull_weights, ← tail_simplex, image_image, image_image]
  exact Set.image_congr fun w hw => weighted_edges p w hw.2

private theorem volume_coordinates (s : Set (EuclideanSpace ℝ (Fin n))) :
    volume s = volume (WithLp.ofLp '' s) := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv
    (WithLp.ofLp '' s)
  change volume (WithLp.ofLp ⁻¹' (WithLp.ofLp '' s)) = _ at h
  exact (congrArg volume (Set.preimage_image_eq s (WithLp.ofLp_injective 2))).symm.trans h

private theorem volume_translate (a : Fin n → ℝ) (S : Set (Fin n → ℝ)) :
    volume ((fun x => a + x) '' S) = volume S := by
  have h : (fun x => a + x) '' S = (fun x => -a + x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨-a + x, hx, add_neg_cancel_left a x⟩
  rw [h, measure_preimage_add]

/-- Lebesgue volume of a labelled convex hull, including repeated or affinely dependent
vertices. In dimension zero the point has volume one. -/
theorem volume_convexHull :
    volume (convexHull ℝ (range p)) = ENNReal.ofReal (|(edgeMatrix p).det| / (n.factorial : ℝ)) := by
  rw [volume_coordinates, hull_coordinates, volume_translate, Measure.addHaar_image_linearMap,
    LinearMap.det_toLin', volume_coordinateSimplex n zero_le_one, one_pow,
    ← ENNReal.ofReal_mul (abs_nonneg _), mul_one_div]

variable {p} {D : SimplexSquaredDistances n}

/-- Squared ambient Lebesgue volume is the given Cayley–Menger normalization. -/
theorem Realizes.volume_convexHull_sq (h : Realizes D p) :
    volume (convexHull ℝ (range p)) ^ 2 = ENNReal.ofReal (simplexVolumeSqN D) := by
  rw [volume_convexHull, h.volume_eq_coordinate_det_sq, ← ENNReal.ofReal_pow (by positivity),
    div_pow, sq_abs, div_pow]

theorem Realizes.simplexVolumeSqN_eq_volume (h : Realizes D p) :
    simplexVolumeSqN D = (volume (convexHull ℝ (range p))).toReal ^ 2 := by
  rw [← ENNReal.toReal_pow, h.volume_convexHull_sq, ENNReal.toReal_ofReal h.volume_nonneg]

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {x : Fin (n + 1) → E}

/-- The ambient dimension fixes which Lebesgue measure is meant. The hull may have
smaller affine dimension, in which case its ambient volume vanishes. -/
theorem Realizes.volume_convexHull_sq_of_finrank (h : Realizes D x)
    (hd : Module.finrank ℝ E = n) :
    volume (convexHull ℝ (range x)) ^ 2 = ENNReal.ofReal (simplexVolumeSqN D) := by
  let b : OrthonormalBasis (Fin n) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  have hr : Realizes D (b.repr ∘ x) := by
    intro i j
    rw [h i j, Function.comp_apply, Function.comp_apply, b.repr.isometry.dist_eq]
  have he (S : Set E) : volume S = volume (b.repr '' S) := by
    have hs := b.measurePreserving_measurableEquiv.measure_preimage_equiv (b.repr '' S)
    change volume (b.repr ⁻¹' (b.repr '' S)) = _ at hs
    rwa [Set.preimage_image_eq S b.repr.injective] at hs
  rw [he, ← hr.volume_convexHull_sq, Set.range_comp]
  exact congrArg (fun s => volume s ^ 2)
    (b.repr.toLinearEquiv.toLinearMap.image_convexHull (Set.range x))

theorem Realizes.volume_convexHull_zero_iff (h : Realizes D x) (hd : Module.finrank ℝ E = n) :
    volume (convexHull ℝ (range x)) = 0 ↔ ¬ AffineIndependent ℝ x := by
  rw [← h.volume_zero_iff, ← sq_eq_zero_iff, h.volume_convexHull_sq_of_finrank hd,
    ENNReal.ofReal_eq_zero]
  exact ⟨fun hle => le_antisymm hle h.volume_nonneg, fun he => he.le⟩

theorem Realizes.volume_convexHull_pos_iff (h : Realizes D x) (hd : Module.finrank ℝ E = n) :
    0 < volume (convexHull ℝ (range x)) ↔ AffineIndependent ℝ x := by
  rw [pos_iff_ne_zero, ne_eq, h.volume_convexHull_zero_iff hd, not_not]

theorem Realizes.simplexVolumeSqN_eq_volume_of_finrank (h : Realizes D x)
    (hd : Module.finrank ℝ E = n) :
    simplexVolumeSqN D = (volume (convexHull ℝ (range x))).toReal ^ 2 := by
  rw [← ENNReal.toReal_pow, h.volume_convexHull_sq_of_finrank hd,
    ENNReal.toReal_ofReal h.volume_nonneg]

/-- Ambient volume vanishes exactly when
the convex hull is contained in a proper affine subspace. -/
theorem volume_hull_zero_iff_proper_span :
    volume (convexHull ℝ (range x)) = 0 ↔ affineSpan ℝ (range x) ≠ ⊤ := by
  constructor
  · intro hv hs
    have hi := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr hs
    exact (lt_of_lt_of_le (isOpen_interior.measure_pos volume hi)
      (measure_mono interior_subset)).ne' hv
  · exact fun hs => measure_mono_null (convexHull_subset_affineSpan (range x))
      (Measure.addHaar_affineSubspace volume _ hs)

/-- Across all finite ambient dimensions, equality holds in the matching dimension
or when both sides vanish. Affine dependence and a proper span are distinct tests. -/
theorem Realizes.ambient_volume_criterion (h : Realizes D x) :
    volume (convexHull ℝ (range x)) ^ 2 = ENNReal.ofReal (simplexVolumeSqN D) ↔
      Module.finrank ℝ E = n ∨ (¬ AffineIndependent ℝ x ∧ affineSpan ℝ (range x) ≠ ⊤) := by
  have hz : ENNReal.ofReal (simplexVolumeSqN D) = 0 ↔ ¬ AffineIndependent ℝ x := by
    rw [ENNReal.ofReal_eq_zero, ← h.volume_zero_iff]
    exact ⟨fun hle => le_antisymm hle h.volume_nonneg, fun he => he.le⟩
  constructor
  · intro he
    have heq : affineSpan ℝ (range x) ≠ ⊤ ↔ ¬ AffineIndependent ℝ x := by
      rw [← volume_hull_zero_iff_proper_span, ← sq_eq_zero_iff, he, hz]
    by_cases hs : affineSpan ℝ (range x) = ⊤
    · left
      have hi : AffineIndependent ℝ x := not_not.mp (mt heq.mpr (not_not.mpr hs))
      have hv := (affineIndependent_iff_finrank_vectorSpan_eq ℝ x (Fintype.card_fin _)).mp hi
      rw [← direction_affineSpan, hs, AffineSubspace.direction_top, finrank_top] at hv
      exact hv
    · exact Or.inr ⟨heq.mp hs, hs⟩
  · rintro (hd | ⟨hi, hs⟩)
    · exact h.volume_convexHull_sq_of_finrank hd
    · rw [volume_hull_zero_iff_proper_span.mpr hs, hz.mpr hi, zero_pow (by decide : 2 ≠ 0)]

/-- Taking the nonnegative root recovers volume itself. -/
theorem Realizes.volume_convexHull_eq_sqrt (h : Realizes D x)
    (hd : Module.finrank ℝ E = n) :
    volume (convexHull ℝ (range x)) = ENNReal.ofReal (Real.sqrt (simplexVolumeSqN D)) := by
  apply (ENNReal.pow_right_strictMono two_ne_zero).injective
  change volume (convexHull ℝ (range x)) ^ 2 = ENNReal.ofReal (Real.sqrt (simplexVolumeSqN D)) ^ 2
  rw [h.volume_convexHull_sq_of_finrank hd, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt h.volume_nonneg]

end Ambient

open CayleyMengerPolynomial

/-- In three dimensions the six inputs are the squared lengths in order
01, 02, 03, 12, 13, 23. Flat tetrahedra are included. -/
theorem Realizes.tetrahedron_volume {a : SqEdges} {x : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (h : Realizes (tetrahedron a) x) :
    (volume (convexHull ℝ (range x))).toReal ^ 2 = cm3 a / 288 := by
  rw [← h.simplexVolumeSqN_eq_volume, volume_tetrahedron]

theorem Realizes.cubic_eq_volume {A : SimplexSquaredDistances 3}
    {x : Fin 4 → EuclideanSpace ℝ (Fin 3)} (h : Realizes A x) :
    cm3 (edgeList A) = 288 * (volume (convexHull ℝ (range x))).toReal ^ 2 := by
  have hx : Realizes (tetrahedron (edgeList A)) x := by rwa [tetrahedron_edgeList]
  rw [hx.tetrahedron_volume]
  ring

end

end RecognitionPhysics.Geometry.CayleyMengerN
