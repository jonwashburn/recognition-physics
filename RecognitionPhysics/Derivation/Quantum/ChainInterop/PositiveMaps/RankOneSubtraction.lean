import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SingularCompletion
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem positive_quadratic_real {B : Type*} [Fintype B]
    {A : Operator B} (hA : A.PosSemidef) (x : B → ℂ) :
    ((star x ⬝ᵥ A *ᵥ x).re : ℂ) = star x ⬝ᵥ A *ᵥ x := by
  have hi := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).2
  apply Complex.ext
  · rfl
  · exact hi

theorem positive_quadratic_cauchy {B : Type*} [Fintype B]
    {A : Operator B} (hA : A.PosSemidef) (w x : B → ℂ) :
    Complex.normSq (star w ⬝ᵥ A *ᵥ x) ≤
      (star w ⬝ᵥ A *ᵥ w).re * (star x ⬝ᵥ A *ᵥ x).re := by
  letI := A.toSeminormedAddCommGroup hA
  letI := A.toInnerProductSpace hA
  have h := inner_mul_inner_self_le (𝕜 := ℂ) w x
  rw [norm_inner_symm x w] at h
  change ‖(A *ᵥ x) ⬝ᵥ star w‖ * ‖(A *ᵥ x) ⬝ᵥ star w‖ ≤
    ((A *ᵥ w) ⬝ᵥ star w).re * ((A *ᵥ x) ⬝ᵥ star x).re at h
  simpa only [dotProduct_comm (A *ᵥ x) (star w),
    dotProduct_comm (A *ᵥ w) (star w), dotProduct_comm (A *ᵥ x) (star x),
    Complex.normSq_eq_norm_sq, pow_two] using h

theorem positive_range_quadratic_pos {B : Type*} [Fintype B]
    {A : Operator B} (hA : A.PosSemidef) (w : B → ℂ) (hw : A *ᵥ w ≠ 0) :
    0 < (star w ⬝ᵥ A *ᵥ w).re := by
  have hn := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg w)).1
  refine lt_of_le_of_ne hn ?_
  intro hz
  apply hw
  apply (hA.dotProduct_mulVec_zero_iff w).mp
  rw [← positive_quadratic_real hA w, ← hz, Complex.ofReal_zero]

theorem positive_range_sub_pure {B : Type*} [Fintype B]
    {A : Operator B} (hA : A.PosSemidef) (w : B → ℂ) (t : ℝ)
    (ht : 0 ≤ t) (hq : t * (star w ⬝ᵥ A *ᵥ w).re ≤ 1) :
    (A - t • pure (A *ᵥ w)).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.1.sub ((pure_positive (A *ᵥ w)).smul ht).1)
  intro x
  have he : star (A *ᵥ w) ⬝ᵥ x = star w ⬝ᵥ A *ᵥ x := by
    rw [Matrix.star_mulVec, hA.1.eq, ← dotProduct_mulVec]
  have hc := positive_quadratic_cauchy hA w x
  have hx := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1
  have hb : t * Complex.normSq (star (A *ᵥ w) ⬝ᵥ x) ≤
      (star x ⬝ᵥ A *ᵥ x).re := by
    rw [he]
    calc
      _ ≤ t * ((star w ⬝ᵥ A *ᵥ w).re * (star x ⬝ᵥ A *ᵥ x).re) :=
        mul_le_mul_of_nonneg_left hc ht
      _ = (t * (star w ⬝ᵥ A *ᵥ w).re) * (star x ⬝ᵥ A *ᵥ x).re :=
        (mul_assoc _ _ _).symm
      _ ≤ 1 * (star x ⬝ᵥ A *ᵥ x).re := mul_le_mul_of_nonneg_right hq hx
      _ = _ := one_mul _
  have hf : star x ⬝ᵥ (A - t • pure (A *ᵥ w)) *ᵥ x =
      ((star x ⬝ᵥ A *ᵥ x).re -
        t * Complex.normSq (star (A *ᵥ w) ⬝ᵥ x) : ℝ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, pure_quadratic, ← positive_quadratic_real hA x]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.real_smul,
      Complex.ofReal_re]
  rw [hf]
  exact_mod_cast sub_nonneg.mpr hb

theorem range_sub_pure_kernel {B : Type*} [Fintype B]
    {A : Operator B} (hA : A.IsHermitian) (w x : B → ℂ)
    (hx : A *ᵥ x = 0) (t : ℝ) :
    (A - t • pure (A *ᵥ w)) *ᵥ x = 0 := by
  have he : star (A *ᵥ w) ⬝ᵥ x = 0 := by
    rw [Matrix.star_mulVec, hA.eq, ← dotProduct_mulVec, hx, dotProduct_zero]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, pure, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, he, zero_smul, smul_zero, hx, sub_self]

theorem range_sub_pure_endpoint_kernel {B : Type*} [Fintype B]
    {A : Operator B} (hA : A.PosSemidef) (w : B → ℂ) (t : ℝ)
    (ht : t * (star w ⬝ᵥ A *ᵥ w).re = 1) :
    (A - t • pure (A *ᵥ w)) *ᵥ w = 0 := by
  have he : star (A *ᵥ w) ⬝ᵥ w = star w ⬝ᵥ A *ᵥ w := by
    rw [Matrix.star_mulVec, hA.1.eq, ← dotProduct_mulVec]
  have hc : (t : ℂ) * (star w ⬝ᵥ A *ᵥ w) = 1 := by
    rw [← positive_quadratic_real hA w, ← Complex.ofReal_mul, ht,
      Complex.ofReal_one]
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, pure, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul, he]
  change A *ᵥ w - (t : ℂ) • ((star w ⬝ᵥ A *ᵥ w) • (A *ᵥ w)) = 0
  rw [smul_smul, hc, one_smul, sub_self]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
