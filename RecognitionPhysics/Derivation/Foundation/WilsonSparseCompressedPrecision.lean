import RecognitionPhysics.Derivation.Foundation.WilsonSparseProjectionGap
import RecognitionPhysics.Derivation.Foundation.WilsonCompressedPrecision

namespace RecognitionPhysics.Derivation.Foundation.WilsonSparseCompressedPrecision

open WilsonSparseProjectionGap WilsonCompressedPrecision
open WilsonConditionalInverseComparison
open scoped InnerProductSpace BigOperators
set_option autoImplicit false
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coordinateSubspace (S : Finset ι) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {x | ∀ i, i ∉ S → x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i hi; simp [hx i hi, hy i hi]
  smul_mem' := by intro c x hx i hi; simp [hx i hi]

def coordinateMask (S : Finset ι) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i => if i ∈ S then x i else 0)

theorem coordinate_projection (S : Finset ι) (x : EuclideanSpace ℝ ι) :
    (coordinateSubspace S).orthogonalProjectionFn x = coordinateMask S x := by
  apply Submodule.eq_orthogonalProjectionFn_of_mem_of_inner_eq_zero
  · intro i hi
    simp [coordinateMask, hi]
  · intro y hy
    rw [PiLp.inner_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ S
    · simp [coordinateMask, hi]
    · have hyi : y i = 0 := hy i hi
      simp [hyi]

theorem weighted_energy_ge_good_norm
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) (S : Finset ι)
    (t : ι → ℝ) (a : ℝ) (ha : 0 ≤ a) (ht : ∀ i, 0 ≤ t i)
    (hgood : ∀ i, i ∉ S → a ≤ t i) (v : E) :
    a * ‖(v : EuclideanSpace ℝ ι) -
      (coordinateSubspace S).orthogonalProjectionFn v‖ ^ 2 ≤
      quadratic (compressedPrecision E t) v := by
  rw [coordinate_projection, quadratic, compressedPrecision_hform]
  have hn : ‖(v : EuclideanSpace ℝ ι) - coordinateMask S v‖ ^ 2 =
      ∑ i, (((v : EuclideanSpace ℝ ι) - coordinateMask S v) i) ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      EuclideanSpace.norm_sq_eq ((v : EuclideanSpace ℝ ι) - coordinateMask S v)
  rw [hn, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i ∈ S
  · simp only [PiLp.sub_apply, coordinateMask, PiLp.toLp_apply, if_pos hi,
      sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    nlinarith [mul_nonneg (ht i) (sq_nonneg ((v : EuclideanSpace ℝ ι) i))]
  · simp only [PiLp.sub_apply, coordinateMask, PiLp.toLp_apply, if_neg hi, sub_zero]
    have h := mul_le_mul_of_nonneg_right (hgood i hi)
      (sq_nonneg ((v : EuclideanSpace ℝ ι) i))
    nlinarith

theorem sparse_compressed_coercivity
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) (S : Finset ι)
    (K : EuclideanSpace ℝ ι →ₗ[ℝ] V) (L b a : ℝ)
    (hL : 0 < L) (hbL : b ≤ L) (ha : 0 ≤ a)
    (hker : ∀ x ∈ E, K x = 0)
    (hupper : ∀ x, ‖K x‖ ^ 2 ≤ L * ‖x‖ ^ 2)
    (hlower : ∀ x ∈ coordinateSubspace S, b * ‖x‖ ^ 2 ≤ ‖K x‖ ^ 2)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hgood : ∀ i, i ∉ S → a ≤ t i) (v : E) :
    (a * b / L) * ‖v‖ ^ 2 ≤ quadratic (compressedPrecision E t) v := by
  have h := good_projection_coercivity E (coordinateSubspace S) K L b
    hL hbL hker hupper hlower (v : EuclideanSpace ℝ ι) v.property
  have hm := mul_le_mul_of_nonneg_left h ha
  have he := weighted_energy_ge_good_norm E S t a ha ht hgood v
  change (a * b / L) * ‖(v : EuclideanSpace ℝ ι)‖ ^ 2 ≤ _
  convert hm.trans he using 1 <;> ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonSparseCompressedPrecision
