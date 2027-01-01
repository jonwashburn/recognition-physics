import RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.WilsonNativeLeaveOneFaceBound
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open RecognitionPhysics.Derivation.Foundation.WilsonSourceConditionalTransfer
open scoped InnerProductSpace BigOperators
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def diagonalPrecision (t : ι → ℝ) : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (fun i => t i * x i)
  map_add' x y := by
    ext i
    simp [mul_add, PiLp.toLp_apply]
  map_smul' c x := by
    ext i
    simp [mul_assoc, mul_comm, mul_left_comm, PiLp.toLp_apply]

@[simp] theorem diagonalPrecision_apply (t : ι → ℝ) (x : EuclideanSpace ℝ ι)
    (i : ι) : diagonalPrecision t x i = t i * x i := by
  rfl

theorem diagonalPrecision_hform (t : ι → ℝ)
    (x y : EuclideanSpace ℝ ι) :
    ⟪x, diagonalPrecision t y⟫_ℝ = ∑ i, t i * x i * y i := by
  rw [PiLp.inner_apply]
  simp only [diagonalPrecision_apply, PiLp.toLp_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem diagonalPrecision_strict_positive (t : ι → ℝ)
    (ht : ∀ i, 0 < t i) :
    StrictPositive (diagonalPrecision t) := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx
    apply (WithLp.toLp_eq_zero 2).2
    funext i
    exact h i
  rw [quadratic, diagonalPrecision_hform]
  have hsum : ∑ i, t i * x i * x i = ∑ i, t i * (x i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (ht j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (ht i) (sq_pos_of_ne_zero hi)⟩

theorem diagonalPrecision_symm (t : ι → ℝ) :
    (diagonalPrecision t).IsSymmetric := by
  intro x y
  calc
    ⟪diagonalPrecision t x, y⟫_ℝ = ⟪y, diagonalPrecision t x⟫_ℝ :=
      real_inner_comm _ _
    _ = ∑ i, t i * y i * x i := diagonalPrecision_hform t y x
    _ = ∑ i, t i * x i * y i := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ⟪x, diagonalPrecision t y⟫_ℝ :=
      (diagonalPrecision_hform t x y).symm

theorem diagonalPrecision_solution (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (h : EuclideanSpace ℝ ι) :
    diagonalPrecision t (WithLp.toLp 2 (fun i => h i / t i)) = h := by
  ext i
  simp only [diagonalPrecision_apply, PiLp.toLp_apply]
  field_simp [ne_of_gt (ht i)]

theorem diagonalPrecision_inverse_apply (t : ι → ℝ) (ht : ∀ i, 0 < t i)
    (h : EuclideanSpace ℝ ι) :
    inverse (diagonalPrecision t) (diagonalPrecision_strict_positive t ht) h =
      WithLp.toLp 2 (fun i => h i / t i) := by
  symm
  apply inverse_unique
  exact diagonalPrecision_solution t ht h

theorem diagonal_coordinate_dominance_native
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i) (j : ι) :
    ∀ x : EuclideanSpace ℝ ι,
      t j * ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ ^ 2 ≤
        quadratic (diagonalPrecision t) x := by
  intro x
  have hdiag : quadratic (diagonalPrecision t) x = ∑ i, t i * (x i)^2 := by
    rw [quadratic, diagonalPrecision_hform]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hz : ⟪EuclideanSpace.single j (1 : ℝ), x⟫_ℝ = x j := by
    simp [EuclideanSpace.inner_single_left]
  rw [hz, hdiag]
  exact Finset.single_le_sum (fun i _ => mul_nonneg (ht i) (sq_nonneg _))
    (Finset.mem_univ j)

private theorem diagonalPrecision_coordinate_bound
    (t : ι → ℝ) (a : ℝ) (ha : 0 < a) (ht : ∀ i, a ≤ t i)
    (h : EuclideanSpace ℝ ι) (i : ι) :
    (h i / t i)^2 ≤ (h i / a)^2 := by
  have hti : 0 < t i := lt_of_lt_of_le ha (ht i)
  have hsq : a^2 ≤ (t i)^2 := by
    have hdiff : 0 ≤ t i - a := sub_nonneg.mpr (ht i)
    nlinarith [sq_nonneg (t i - a)]
  rw [div_pow, div_pow]
  apply (div_le_div_iff₀ (sq_pos_of_pos hti) (sq_pos_of_pos ha)).2
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg (h i))

theorem diagonalPrecision_inverse_square_sum_bound
    (t : ι → ℝ) (a : ℝ) (ha : 0 < a) (ht : ∀ i, a ≤ t i)
    (h : EuclideanSpace ℝ ι) :
    (∑ i, (h i / t i)^2) ≤ a⁻¹ ^ 2 * (∑ i, (h i)^2) := by
  calc
    (∑ i, (h i / t i)^2) ≤ ∑ i, (h i / a)^2 :=
      Finset.sum_le_sum (fun i _ => diagonalPrecision_coordinate_bound t a ha ht h i)
    _ = a⁻¹ ^ 2 * (∑ i, (h i)^2) := by
      simp_rw [div_pow, div_eq_mul_inv]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

def facePrecision (t : ι → ℝ) (a : ℝ) (j : ι) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
  update (diagonalPrecision t) (EuclideanSpace.single j (1 : ℝ)) (a - t j)

theorem facePrecision_strict_positive
    (t : ι → ℝ) (a : ℝ) (j : ι) (ht : ∀ i, 0 < t i) (ha : 0 < a)
    (haj : a ≤ t j) :
    StrictPositive (facePrecision t a j) := by
  unfold facePrecision
  apply update_strict_positive (diagonalPrecision t)
    (diagonalPrecision_strict_positive t ht)
    (EuclideanSpace.single j (1 : ℝ)) (t j) a ha
  exact diagonal_coordinate_dominance_native t (fun i => (ht i).le) j

theorem forced_face_response_le
    (t : ι → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ht : ∀ i, a ≤ t i ∧ t i ≤ b)
    (H : EuclideanSpace ℝ ι) (j : ι) :
    let A := diagonalPrecision t
    let hA := diagonalPrecision_strict_positive t
      (fun i => lt_of_lt_of_le ha (ht i).1)
    let z := EuclideanSpace.single j (1 : ℝ)
    let hdom := diagonal_coordinate_dominance_native t
      (fun i => (lt_of_lt_of_le ha (ht i).1).le) j
    let response := ⟪z, inverse (facePrecision t a j)
      (facePrecision_strict_positive t a j
        (fun i => lt_of_lt_of_le ha (ht i).1) ha (ht j).1) H⟫_ℝ
    let common := ⟪z, inverse A hA H⟫_ℝ
    response ^ 2 ≤ (b / a)^2 * common ^ 2 := by
  dsimp
  let A := diagonalPrecision t
  let hA := diagonalPrecision_strict_positive t
    (fun i => lt_of_lt_of_le ha (ht i).1)
  let z := EuclideanSpace.single j (1 : ℝ)
  let hdom := diagonal_coordinate_dominance_native t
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
    have habpos : 0 < b := lt_of_lt_of_le ha hab
    have hbt : t j ≤ b := (ht j).2
    have hdiv : a / b ≤ a / t j := by
      apply (div_le_div_iff₀ habpos (lt_of_lt_of_le ha (ht j).1)).2
      nlinarith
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
  have habs : |⟪z, inverse (facePrecision t a j) hnew H⟫_ℝ| ≤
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
  simpa only [sq_abs, mul_pow] using hs

theorem leave_one_face_volume_free_bound
    (t : ι → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (ht : ∀ i, a ≤ t i ∧ t i ≤ b)
    (H : EuclideanSpace ℝ ι) :
    ∑ j, (⟪EuclideanSpace.single j (1 : ℝ),
      inverse (facePrecision t a j)
        (facePrecision_strict_positive t a j
          (fun i => lt_of_lt_of_le ha (ht i).1) ha (ht j).1) H⟫_ℝ)^2 ≤
      b^2 * a⁻¹^4 * (∑ i, (H i)^2) := by
  let A := diagonalPrecision t
  let hA := diagonalPrecision_strict_positive t
    (fun i => lt_of_lt_of_le ha (ht i).1)
  have hsum : ∀ j, (⟪EuclideanSpace.single j (1 : ℝ),
      inverse (facePrecision t a j)
        (facePrecision_strict_positive t a j
          (fun i => lt_of_lt_of_le ha (ht i).1) ha (ht j).1) H⟫_ℝ)^2 ≤
      (b / a)^2 * (H j / t j)^2 := by
    intro j
    have hp := forced_face_response_le t a b ha hab ht H j
    simpa [facePrecision, EuclideanSpace.inner_single_left,
      diagonalPrecision_inverse_apply t
        (fun i => lt_of_lt_of_le ha (ht i).1) H] using hp
  calc
    (∑ j, (⟪EuclideanSpace.single j (1 : ℝ),
      inverse (facePrecision t a j)
        (facePrecision_strict_positive t a j
          (fun i => lt_of_lt_of_le ha (ht i).1) ha (ht j).1) H⟫_ℝ)^2) ≤
      ∑ j, (b / a)^2 * (H j / t j)^2 :=
        Finset.sum_le_sum (fun j _ => hsum j)
    _ = (b / a)^2 * (∑ j, (H j / t j)^2) := by rw [Finset.mul_sum]
    _ ≤ (b / a)^2 * (a⁻¹^2 * (∑ j, (H j)^2)) := by
      exact mul_le_mul_of_nonneg_left
        (diagonalPrecision_inverse_square_sum_bound t a ha
          (fun i => (ht i).1) H) (sq_nonneg _)
    _ = b^2 * a⁻¹^4 * (∑ i, (H i)^2) := by
      field_simp

end
end RecognitionPhysics.Derivation.Foundation.WilsonNativeLeaveOneFaceBound
