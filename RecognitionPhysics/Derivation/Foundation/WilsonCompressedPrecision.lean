import RecognitionPhysics.Derivation.Foundation.WilsonNativeLeaveOneFaceBound
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.WilsonCompressedPrecision
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
open RecognitionPhysics.Derivation.Foundation.WilsonNativeLeaveOneFaceBound
open scoped InnerProductSpace BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev U := EuclideanSpace ℝ ι

def compressedPrecision (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) :
    E →ₗ[ℝ] E :=
  (E.orthogonalProjection.toLinearMap).comp
    ((diagonalPrecision t).comp E.subtype)

@[simp] theorem compressedPrecision_apply
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (x : E) :
    compressedPrecision E t x =
      E.orthogonalProjection (diagonalPrecision t (x : U (ι := ι))) := rfl

private theorem projection_inner_restrict
    (E : Submodule ℝ (U (ι := ι))) (v : U (ι := ι)) (x : E) :
    ⟪x, E.orthogonalProjection v⟫_ℝ = ⟪(x : U (ι := ι)), v⟫_ℝ := by
  change ⟪(x : U (ι := ι)), (E.orthogonalProjection v : U (ι := ι))⟫_ℝ =
    ⟪(x : U (ι := ι)), v⟫_ℝ
  have hz := E.orthogonalProjectionFn_inner_eq_zero v (x : U (ι := ι)) x.property
  rw [E.orthogonalProjectionFn_eq] at hz
  rw [inner_sub_left] at hz
  have hzx : ⟪(E.orthogonalProjection v : U (ι := ι)),
      (x : U (ι := ι))⟫_ℝ =
      ⟪v, (x : U (ι := ι))⟫_ℝ := by linarith
  calc
    ⟪(x : U (ι := ι)), (E.orthogonalProjection v : U (ι := ι))⟫_ℝ =
        ⟪(E.orthogonalProjection v : U (ι := ι)), (x : U (ι := ι))⟫_ℝ :=
      real_inner_comm _ _
    _ = ⟪v, (x : U (ι := ι))⟫_ℝ := hzx
    _ = ⟪(x : U (ι := ι)), v⟫_ℝ := real_inner_comm _ _

theorem compressedPrecision_hform
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (x y : E) :
    ⟪x, compressedPrecision E t y⟫_ℝ =
      ∑ i, t i * (x : U (ι := ι)) i * (y : U (ι := ι)) i := by
  rw [compressedPrecision_apply, projection_inner_restrict]
  exact diagonalPrecision_hform t (x : U (ι := ι)) (y : U (ι := ι))

theorem compressedPrecision_strict_positive
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (ht : ∀ i, 0 < t i) :
    StrictPositive (compressedPrecision E t) := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, (x : U (ι := ι)) i ≠ 0 := by
    by_contra! h
    apply hx
    apply Subtype.ext
    apply (WithLp.toLp_eq_zero 2).2
    funext i
    exact h i
  rw [quadratic, compressedPrecision_hform]
  have hsum : ∑ i, t i * (x : U (ι := ι)) i * (x : U (ι := ι)) i =
      ∑ i, t i * ((x : U (ι := ι)) i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (ht j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (ht i) (sq_pos_of_ne_zero hi)⟩

def projectedCoordinate (E : Submodule ℝ (U (ι := ι))) (j : ι) : E :=
  E.orthogonalProjection (EuclideanSpace.single j (1 : ℝ))

theorem projectedCoordinate_inner
    (E : Submodule ℝ (U (ι := ι))) (j : ι) (x : E) :
    ⟪projectedCoordinate E j, x⟫_ℝ = (x : U (ι := ι)) j := by
  calc
    ⟪projectedCoordinate E j, x⟫_ℝ =
        ⟪x, projectedCoordinate E j⟫_ℝ := real_inner_comm _ _
    _ = ⟪(x : U (ι := ι)), EuclideanSpace.single j (1 : ℝ)⟫_ℝ :=
      projection_inner_restrict E _ x
    _ = (x : U (ι := ι)) j := by simp [EuclideanSpace.inner_single_right]

theorem compressed_coordinate_dominance
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (j : ι) :
    ∀ x : E, t j * ⟪projectedCoordinate E j, x⟫_ℝ ^ 2 ≤
      quadratic (compressedPrecision E t) x := by
  intro x
  rw [projectedCoordinate_inner, quadratic, compressedPrecision_hform]
  have hsum : ∑ i, t i * (x : U (ι := ι)) i * (x : U (ι := ι)) i =
      ∑ i, t i * ((x : U (ι := ι)) i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]
  exact Finset.single_le_sum (fun i _ => mul_nonneg (ht i) (sq_nonneg _))
    (Finset.mem_univ j)

theorem compressedPrecision_symm
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) :
    (compressedPrecision E t).IsSymmetric := by
  intro x y
  calc
    ⟪compressedPrecision E t x, y⟫_ℝ = ⟪y, compressedPrecision E t x⟫_ℝ :=
      real_inner_comm _ _
    _ = ∑ i, t i * (y : U (ι := ι)) i * (x : U (ι := ι)) i :=
      compressedPrecision_hform E t y x
    _ = ∑ i, t i * (x : U (ι := ι)) i * (y : U (ι := ι)) i := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ⟪x, compressedPrecision E t y⟫_ℝ :=
      (compressedPrecision_hform E t x y).symm

private theorem compressed_inverse_norm_sq_bound
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (a : ℝ) (ha : 0 < a)
    (ht : ∀ i, a ≤ t i) (H : E) :
    ‖inverse (compressedPrecision E t)
      (compressedPrecision_strict_positive E t
        (fun i => lt_of_lt_of_le ha (ht i))) H‖ ^ 2 ≤
      a⁻¹ ^ 2 * ‖H‖ ^ 2 := by
  let A := compressedPrecision E t
  let hA := compressedPrecision_strict_positive E t
    (fun i => lt_of_lt_of_le ha (ht i))
  let y := inverse A hA H
  have heq : A y = H := inverse_equation A hA H
  have hcoerc : a * ‖y‖ ^ 2 ≤ quadratic A y := by
    change a * ‖(y : U (ι := ι))‖ ^ 2 ≤ quadratic A y
    rw [quadratic, compressedPrecision_hform]
    have hn : ‖(y : U (ι := ι))‖ ^ 2 =
        ∑ i, ((y : U (ι := ι)) i) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (EuclideanSpace.norm_sq_eq (y : U (ι := ι)))
    rw [hn]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    calc
      a * ((y : U (ι := ι)) i) ^ 2 ≤
          t i * ((y : U (ι := ι)) i) ^ 2 :=
        mul_le_mul_of_nonneg_right (ht i) (sq_nonneg _)
      _ = t i * ((y : U (ι := ι)) i) * ((y : U (ι := ι)) i) := by ring
  have hupper : quadratic A y ≤ ‖H‖ * ‖y‖ := by
    rw [quadratic, heq, real_inner_comm]
    exact real_inner_le_norm _ _
  by_cases hy : y = 0
  · change ‖y‖ ^ 2 ≤ a⁻¹ ^ 2 * ‖H‖ ^ 2
    rw [hy]
    have hnon : 0 ≤ a⁻¹ ^ 2 * ‖H‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    simpa using hnon
  · have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hlin : a * ‖y‖ ≤ ‖H‖ := by nlinarith [hcoerc, hupper]
    have hdiv : ‖y‖ ≤ ‖H‖ / a := (le_div_iff₀ ha).2 (by simpa [mul_comm] using hlin)
    have := sq_le_sq₀ (norm_nonneg y) (div_nonneg (norm_nonneg H) ha.le)
    have hs := this.mpr hdiv
    simpa [y, A, hA, div_pow, div_eq_mul_inv, mul_assoc, mul_pow, inv_pow,
      mul_comm, mul_left_comm, mul_assoc] using hs

theorem compressed_inverse_coordinate_square_sum_bound
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (a : ℝ) (ha : 0 < a)
    (ht : ∀ i, a ≤ t i) (H : E) :
    (∑ i, ((((inverse (compressedPrecision E t)
      (compressedPrecision_strict_positive E t
        (fun i => lt_of_lt_of_le ha (ht i)))) H : E) : U (ι := ι)) i) ^ 2) ≤
      a⁻¹ ^ 2 * ‖H‖ ^ 2 := by
  have hy := compressed_inverse_norm_sq_bound E t a ha ht H
  let z : E := inverse (compressedPrecision E t)
      (compressedPrecision_strict_positive E t
        (fun i => lt_of_lt_of_le ha (ht i))) H
  have hz : ‖(z : U (ι := ι))‖ ^ 2 =
      ∑ i, ((z : U (ι := ι)) i) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (EuclideanSpace.norm_sq_eq (z : U (ι := ι)))
  change (∑ i, ((z : U (ι := ι)) i) ^ 2) ≤
      a⁻¹ ^ 2 * ‖H‖ ^ 2
  rw [← hz]
  simpa [z] using hy

def compressedFacePrecision (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ)
    (a : ℝ) (j : ι) : E →ₗ[ℝ] E :=
  update (compressedPrecision E t) (projectedCoordinate E j) (a - t j)

theorem compressedFacePrecision_strict_positive
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (a : ℝ) (j : ι)
    (ht : ∀ i, 0 < t i) (ha : 0 < a) (haj : a ≤ t j) :
    StrictPositive (compressedFacePrecision E t a j) := by
  unfold compressedFacePrecision
  apply update_strict_positive (compressedPrecision E t)
    (compressedPrecision_strict_positive E t ht)
    (projectedCoordinate E j) (t j) a ha
  exact compressed_coordinate_dominance E t (fun i => (ht i).le) j

theorem compressed_forced_face_response_le
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (ht : ∀ i, a ≤ t i ∧ t i ≤ b) (H : E) (j : ι) :
    ⟪projectedCoordinate E j,
      inverse (compressedFacePrecision E t a j)
        (compressedFacePrecision_strict_positive E t a j
          (fun i => lt_of_lt_of_le ha (ht i).1) ha (ht j).1) H⟫_ℝ ^ 2 ≤
      (b / a) ^ 2 *
        ⟪projectedCoordinate E j,
          inverse (compressedPrecision E t)
            (compressedPrecision_strict_positive E t
              (fun i => lt_of_lt_of_le ha (ht i).1)) H⟫_ℝ ^ 2 := by
  let A := compressedPrecision E t
  let hA := compressedPrecision_strict_positive E t
    (fun i => lt_of_lt_of_le ha (ht i).1)
  let z := projectedCoordinate E j
  let hdom := compressed_coordinate_dominance E t
    (fun i => (lt_of_lt_of_le ha (ht i).1).le) j
  let hnew := update_strict_positive A hA z (t j) a ha hdom
  have hresp := native_diagonal_response A hA z H (t j) a
    (lt_of_lt_of_le ha (ht j).1) ha (ht j).1 hdom
  let d := denominator (t j) a ⟪z, inverse A hA z⟫_ℝ
  have hd : 0 < d := by
    exact (denominator_bounds (t j) a _
      (lt_of_lt_of_le ha (ht j).1) ha (ht j).1
      (inverse_coordinate_bounds A hA z (t j) hdom).1
      (inverse_coordinate_bounds A hA z (t j) hdom).2).1
  have hdb : a / b ≤ d := by
    have hfirst := hresp.1
    have hbpos : 0 < b := lt_of_lt_of_le ha hab
    have hdiv : a / b ≤ a / t j := by
      apply (div_le_div_iff₀ hbpos (lt_of_lt_of_le ha (ht j).1)).2
      nlinarith [hab, (ht j).2]
    exact hdiv.trans hfirst
  have hinv : d⁻¹ ≤ b / a := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hd).2
    have hbpos : 0 < b := lt_of_lt_of_le ha hab
    have hmul : a ≤ b * d := by
      calc
        a = b * (a / b) := by field_simp
        _ ≤ b * d := mul_le_mul_of_nonneg_left hdb hbpos.le
    have haux : 1 * a ≤ b * d := by simpa only [one_mul] using hmul
    calc
      1 ≤ (b * d) / a := (le_div_iff₀ ha).2 haux
      _ = b / a * d := by ring
  have habs :
      |⟪z, inverse (compressedFacePrecision E t a j) hnew H⟫_ℝ| ≤
        (b / a) * |⟪z, inverse A hA H⟫_ℝ| := by
    change |⟪z, inverse (update A z (a - t j)) hnew H⟫_ℝ| ≤
      (b / a) * |⟪z, inverse A hA H⟫_ℝ|
    rw [hresp.2.2, abs_div, abs_of_pos hd]
    calc
      |⟪z, inverse A hA H⟫_ℝ| / d =
          |⟪z, inverse A hA H⟫_ℝ| * d⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ |⟪z, inverse A hA H⟫_ℝ| * (b / a) :=
        mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = (b / a) * |⟪z, inverse A hA H⟫_ℝ| := by ring
  have hbapos : 0 ≤ b / a := div_nonneg (le_of_lt (lt_of_lt_of_le ha hab)) ha.le
  have hs := (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg hbapos (abs_nonneg _))).2 habs
  simpa only [sq_abs, mul_pow, compressedFacePrecision, A, hA, z] using hs

theorem compressed_leave_one_face_volume_free_bound
    (E : Submodule ℝ (U (ι := ι))) (t : ι → ℝ) (a b : ℝ)
    (ha : 0 < a) (hab : a ≤ b)
    (ht : ∀ i, a ≤ t i ∧ t i ≤ b) (H : E) :
    ∑ j, (⟪projectedCoordinate E j,
      inverse (compressedFacePrecision E t a j)
        (compressedFacePrecision_strict_positive E t a j
          (fun i => lt_of_lt_of_le ha (ht i).1) ha (ht j).1) H⟫_ℝ) ^ 2 ≤
      b ^ 2 * a⁻¹ ^ 4 * ‖H‖ ^ 2 := by
  let A := compressedPrecision E t
  let hA := compressedPrecision_strict_positive E t
    (fun i => lt_of_lt_of_le ha (ht i).1)
  have hsum : ∀ j, (⟪projectedCoordinate E j,
      inverse (compressedFacePrecision E t a j)
        (compressedFacePrecision_strict_positive E t a j
          (fun i => lt_of_lt_of_le ha (ht i).1) ha (ht j).1) H⟫_ℝ) ^ 2 ≤
      (b / a) ^ 2 *
        ⟪projectedCoordinate E j, inverse A hA H⟫_ℝ ^ 2 := by
    intro j
    exact compressed_forced_face_response_le E t a b ha hab ht H j
  calc
    (∑ j, (⟪projectedCoordinate E j,
      inverse (compressedFacePrecision E t a j)
        (compressedFacePrecision_strict_positive E t a j
          (fun i => lt_of_lt_of_le ha (ht i).1) ha (ht j).1) H⟫_ℝ) ^ 2) ≤
      ∑ j, (b / a) ^ 2 *
        ⟪projectedCoordinate E j, inverse A hA H⟫_ℝ ^ 2 :=
      Finset.sum_le_sum (fun j _ => hsum j)
    _ = (b / a) ^ 2 *
        (∑ j, ⟪projectedCoordinate E j, inverse A hA H⟫_ℝ ^ 2) := by
      rw [Finset.mul_sum]
    _ = (b / a) ^ 2 *
        (∑ j, (((inverse A hA H : E) : U (ι := ι)) j) ^ 2) := by
      apply congrArg (fun q : ℝ => (b / a) ^ 2 * q)
      apply Finset.sum_congr rfl
      intro j hj
      rw [projectedCoordinate_inner]
    _ ≤ (b / a) ^ 2 * (a⁻¹ ^ 2 * ‖H‖ ^ 2) := by
      exact mul_le_mul_of_nonneg_left
        (compressed_inverse_coordinate_square_sum_bound E t a ha
          (fun i => (ht i).1) H) (sq_nonneg _)
    _ = b ^ 2 * a⁻¹ ^ 4 * ‖H‖ ^ 2 := by
      field_simp

end
end RecognitionPhysics.Derivation.Foundation.WilsonCompressedPrecision
