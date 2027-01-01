import RecognitionPhysics.Derivation.Foundation.WilsonCompressedPrecision
import RecognitionPhysics.Derivation.Foundation.WilsonNativeClippingGap

namespace RecognitionPhysics.Derivation.Foundation.WilsonCompressedClippingInstantiation

open scoped BigOperators InnerProductSpace
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
open RecognitionPhysics.Derivation.Foundation.WilsonNativeClippingComparison
open RecognitionPhysics.Derivation.Foundation.WilsonNativeClippingGap
open RecognitionPhysics.Derivation.Foundation.WilsonCompressedPrecision
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev U := EuclideanSpace ℝ ι

def compressedCoordinates (E : Submodule ℝ (U (ι := ι))) :
    E →ₗ[ℝ] (ι → ℝ) where
  toFun x := fun i => (x : U (ι := ι)) i
  map_add' x y := by
    ext i
    simp
  map_smul' c x := by
    ext i
    simp

@[simp] theorem compressedCoordinates_apply
    (E : Submodule ℝ (U (ι := ι))) (x : E) (i : ι) :
    compressedCoordinates E x i = (x : U (ι := ι)) i := rfl

theorem compressedCoordinates_weightedBilinear
    (E : Submodule ℝ (U (ι := ι))) (T : ι → ℝ) (x y : E) :
    weightedBilinear T (compressedCoordinates E) x y =
      ⟪x, compressedPrecision E T y⟫_ℝ := by
  unfold weightedBilinear
  rw [compressedPrecision_hform]
  apply Finset.sum_congr rfl
  intro i hi
  simp [compressedCoordinates]

theorem compressedPrecision_update_eq_compressedFace
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (a : ℝ) (j : ι) :
    compressedPrecision E (Function.update t j a) =
      compressedFacePrecision E t a j := by
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℝ
  intro y
  calc
    ⟪compressedPrecision E (Function.update t j a) x, y⟫_ℝ =
        ⟪y, compressedPrecision E (Function.update t j a) x⟫_ℝ :=
      real_inner_comm _ _
    _ =
        ∑ i, (Function.update t j a) i *
        (y : U (ι := ι)) i * (x : U (ι := ι)) i :=
      compressedPrecision_hform E (Function.update t j a) y x
    _ = (∑ i, t i * (y : U (ι := ι)) i * (x : U (ι := ι)) i) +
        (a - t j) * (y : U (ι := ι)) j * (x : U (ι := ι)) j := by
      classical
      let f : ι → ℝ := fun i => t i * (y : U (ι := ι)) i *
        (x : U (ι := ι)) i
      have hf : (fun i => (Function.update t j a) i *
          (y : U (ι := ι)) i * (x : U (ι := ι)) i) =
          Function.update f j (a * (y : U (ι := ι)) j *
            (x : U (ι := ι)) j) := by
        funext i
        by_cases hi : i = j
        · subst i
          simp [f, Function.update_apply]
        · simp [f, Function.update_apply, hi]
      rw [hf, Finset.sum_update_of_mem (Finset.mem_univ j)]
      rw [Finset.sum_eq_add_sum_diff_singleton (Finset.mem_univ j)]
      simp [f]
      ring
    _ = ⟪y, compressedPrecision E t x⟫_ℝ +
        (a - t j) * ⟪projectedCoordinate E j, x⟫_ℝ *
          ⟪y, projectedCoordinate E j⟫_ℝ := by
      have hx := projectedCoordinate_inner E j x
      have hy : ⟪y, projectedCoordinate E j⟫_ℝ = (y : U (ι := ι)) j := by
        rw [real_inner_comm, projectedCoordinate_inner]
      rw [compressedPrecision_hform, hx, hy]
      ring
    _ = ⟪y, compressedFacePrecision E t a j x⟫_ℝ := by
      rw [compressedFacePrecision, update_apply, inner_add_right,
        inner_smul_right]
    _ = ⟪compressedFacePrecision E t a j x, y⟫_ℝ := real_inner_comm _ _

theorem compressed_galerkin_clipping_gap_le
    (E : Submodule ℝ (U (ι := ι))) (T T₀ delta : ι → ℝ) (a : ℝ)
    (H : E) (hT : ∀ i, 0 < T i) (ha : 0 < a)
    (hdelta_nonneg : ∀ i, 0 ≤ delta i)
    (hdelta : ∀ i, delta i = if T i < a then a - T i else 0)
    (hT₀ : ∀ i, T₀ i = T i + delta i) :
    0 ≤ ⟪H,
        inverse (compressedPrecision E T)
          (compressedPrecision_strict_positive E T hT) H -
        inverse (compressedPrecision E T₀)
          (compressedPrecision_strict_positive E T₀
            (fun i => by
              rw [hT₀ i]
              exact lt_of_lt_of_le (hT i)
                (le_add_of_nonneg_right (hdelta_nonneg i)))) H⟫_ℝ ∧
      ⟪H,
          inverse (compressedPrecision E T)
            (compressedPrecision_strict_positive E T hT) H -
          inverse (compressedPrecision E T₀)
            (compressedPrecision_strict_positive E T₀
              (fun i => by
                rw [hT₀ i]
                exact lt_of_lt_of_le (hT i)
                  (le_add_of_nonneg_right (hdelta_nonneg i)))) H⟫_ℝ ≤
        a ^ 2 * lowInverseQuadratic T a (compressedCoordinates E)
          (inverse (compressedPrecision E T₀)
            (compressedPrecision_strict_positive E T₀
              (fun i => by
                rw [hT₀ i]
                exact lt_of_lt_of_le (hT i)
                  (le_add_of_nonneg_right (hdelta_nonneg i)))) H) := by
  let A := compressedPrecision E T
  let A₀ := compressedPrecision E T₀
  let hA := compressedPrecision_strict_positive E T hT
  have hT₀pos : ∀ i, 0 < T₀ i := by
    intro i
    rw [hT₀ i]
    exact lt_of_lt_of_le (hT i) (le_add_of_nonneg_right (hdelta_nonneg i))
  let hA₀ := compressedPrecision_strict_positive E T₀ hT₀pos
  let v := inverse A hA H
  let v₀ := inverse A₀ hA₀ H
  have hform : ∀ y w, weightedBilinear T (compressedCoordinates E) y w =
      ⟪w, A y⟫_ℝ := by
    intro y w
    calc
      weightedBilinear T (compressedCoordinates E) y w =
          weightedBilinear T (compressedCoordinates E) w y := by
        unfold weightedBilinear
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ⟪w, compressedPrecision E T y⟫_ℝ :=
        compressedCoordinates_weightedBilinear E T w y
      _ = ⟪w, A y⟫_ℝ := by rfl
  have hform₀ : ∀ y w, weightedBilinear T₀ (compressedCoordinates E) y w =
      ⟪w, A₀ y⟫_ℝ := by
    intro y w
    calc
      weightedBilinear T₀ (compressedCoordinates E) y w =
          weightedBilinear T₀ (compressedCoordinates E) w y := by
        unfold weightedBilinear
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ⟪w, compressedPrecision E T₀ y⟫_ℝ :=
        compressedCoordinates_weightedBilinear E T₀ w y
      _ = ⟪w, A₀ y⟫_ℝ := by rfl
  have hgal : ∀ w, weightedBilinear T (compressedCoordinates E) v w =
      ⟪H, w⟫_ℝ := inverse_galerkin_equations A hA
        (compressedCoordinates E) T H hform
  have hgal₀ : ∀ w, weightedBilinear T₀ (compressedCoordinates E) v₀ w =
      ⟪H, w⟫_ℝ := inverse_galerkin_equations A₀ hA₀
        (compressedCoordinates E) T₀ H hform₀
  have h := galerkin_clipping_gap_le T T₀ delta a
    (compressedCoordinates E) H v v₀ hT ha hdelta_nonneg hdelta hT₀ hgal hgal₀
  simpa [A, A₀, hA, hA₀, v, v₀] using h

theorem compressed_leave_one_face_volume_free_bound_actual
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (ht : ∀ i, a ≤ t i ∧ t i ≤ b) (H : E) :
    ∑ j, (⟪projectedCoordinate E j,
      inverse (compressedFacePrecision E t a j)
        (compressedFacePrecision_strict_positive E t a j
          (fun i => lt_of_lt_of_le ha (ht i).1) ha (ht j).1) H⟫_ℝ) ^ 2 ≤
      b ^ 2 * a⁻¹ ^ 4 * ‖H‖ ^ 2 :=
  compressed_leave_one_face_volume_free_bound E t a b ha hab ht H

theorem compressed_weighted_clipping_error_le_two_energy_gap
    (E : Submodule ℝ (U (ι := ι))) (T T₀ : ι → ℝ) (H : E)
    (hT : ∀ i, 0 ≤ T i) (hTT₀ : ∀ i, T i ≤ T₀ i)
    (hTpos : ∀ i, 0 < T i) (hT₀pos : ∀ i, 0 < T₀ i) :
    weightedClippingError T T₀ (compressedCoordinates E)
        (inverse (compressedPrecision E T)
          (compressedPrecision_strict_positive E T hTpos) H)
        (inverse (compressedPrecision E T₀)
          (compressedPrecision_strict_positive E T₀ hT₀pos) H) ≤
      2 * ⟪H,
        inverse (compressedPrecision E T)
          (compressedPrecision_strict_positive E T hTpos) H -
        inverse (compressedPrecision E T₀)
          (compressedPrecision_strict_positive E T₀ hT₀pos) H⟫_ℝ := by
  let A := compressedPrecision E T
  let A₀ := compressedPrecision E T₀
  let hA := compressedPrecision_strict_positive E T hTpos
  let hA₀ := compressedPrecision_strict_positive E T₀ hT₀pos
  have hform : ∀ y w, weightedBilinear T (compressedCoordinates E) y w =
      ⟪w, A y⟫_ℝ := by
    intro y w
    calc
      weightedBilinear T (compressedCoordinates E) y w =
          weightedBilinear T (compressedCoordinates E) w y := by
        unfold weightedBilinear
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ⟪w, compressedPrecision E T y⟫_ℝ :=
        compressedCoordinates_weightedBilinear E T w y
      _ = ⟪w, A y⟫_ℝ := by rfl
  have hform₀ : ∀ y w, weightedBilinear T₀ (compressedCoordinates E) y w =
      ⟪w, A₀ y⟫_ℝ := by
    intro y w
    calc
      weightedBilinear T₀ (compressedCoordinates E) y w =
          weightedBilinear T₀ (compressedCoordinates E) w y := by
        unfold weightedBilinear
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ⟪w, compressedPrecision E T₀ y⟫_ℝ :=
        compressedCoordinates_weightedBilinear E T₀ w y
      _ = ⟪w, A₀ y⟫_ℝ := by rfl
  have h := inverse_weighted_clipping_error_le_two_energy_gap
    A A₀ hA hA₀ T T₀ (compressedCoordinates E) H hT hTT₀ hform hform₀
  simpa [A, A₀, hA, hA₀] using h

end
end RecognitionPhysics.Derivation.Foundation.WilsonCompressedClippingInstantiation
