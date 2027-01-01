import RecognitionPhysics.Derivation.Foundation.WilsonSparseCompressedPrecision

namespace RecognitionPhysics.Derivation.Foundation.WilsonSparseCovarianceBound

open WilsonSparseCompressedPrecision WilsonCompressedPrecision
open WilsonConditionalInverseComparison
open scoped InnerProductSpace
set_option autoImplicit false
noncomputable section

variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem sparse_strict_positive
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) (S : Finset ι)
    (K : EuclideanSpace ℝ ι →ₗ[ℝ] V) (L b a : ℝ)
    (hL : 0 < L) (hb : 0 < b) (hbL : b ≤ L) (ha : 0 < a)
    (hker : ∀ x ∈ E, K x = 0)
    (hupper : ∀ x, ‖K x‖ ^ 2 ≤ L * ‖x‖ ^ 2)
    (hlower : ∀ x ∈ coordinateSubspace S, b * ‖x‖ ^ 2 ≤ ‖K x‖ ^ 2)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hgood : ∀ i, i ∉ S → a ≤ t i) :
    StrictPositive (compressedPrecision E t) := by
  intro v hv
  have hc := sparse_compressed_coercivity E S K L b a hL hbL ha.le
    hker hupper hlower t ht hgood v
  exact lt_of_lt_of_le
    (mul_pos (div_pos (mul_pos ha hb) hL) (sq_pos_of_pos (norm_pos_iff.mpr hv))) hc

theorem sparse_inverse_norm
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) (S : Finset ι)
    (K : EuclideanSpace ℝ ι →ₗ[ℝ] V) (L b a : ℝ)
    (hL : 0 < L) (hb : 0 < b) (hbL : b ≤ L) (ha : 0 < a)
    (hker : ∀ x ∈ E, K x = 0)
    (hupper : ∀ x, ‖K x‖ ^ 2 ≤ L * ‖x‖ ^ 2)
    (hlower : ∀ x ∈ coordinateSubspace S, b * ‖x‖ ^ 2 ≤ ‖K x‖ ^ 2)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hgood : ∀ i, i ∉ S → a ≤ t i) (H : E) :
    ‖inverse (compressedPrecision E t)
      (sparse_strict_positive E S K L b a hL hb hbL ha hker hupper hlower t ht hgood) H‖ ≤
      (L / (a * b)) * ‖H‖ := by
  let A := compressedPrecision E t
  let hA := sparse_strict_positive E S K L b a hL hb hbL ha hker hupper hlower t ht hgood
  let y := inverse A hA H
  have hc := sparse_compressed_coercivity E S K L b a hL hbL ha.le
    hker hupper hlower t ht hgood y
  have he : quadratic A y ≤ ‖y‖ * ‖H‖ := by
    rw [quadratic, inverse_equation]
    exact real_inner_le_norm _ _
  by_cases hy : y = 0
  · change ‖y‖ ≤ _
    rw [hy, norm_zero]
    positivity
  · have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hlin : (a * b / L) * ‖y‖ ≤ ‖H‖ := by nlinarith [hc, he]
    have hp : 0 < a * b / L := div_pos (mul_pos ha hb) hL
    have hd : ‖y‖ ≤ ‖H‖ / (a * b / L) := (le_div_iff₀ hp).mpr (by nlinarith)
    change ‖y‖ ≤ _
    convert hd using 1 <;> field_simp <;> ring

theorem cubical_disjoint_coercivity
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) (S : Finset ι)
    (K : EuclideanSpace ℝ ι →ₗ[ℝ] V) (a : ℝ) (ha : 0 ≤ a)
    (hker : ∀ x ∈ E, K x = 0)
    (hupper : ∀ x, ‖K x‖ ^ 2 ≤ 16 * ‖x‖ ^ 2)
    (hlower : ∀ x ∈ coordinateSubspace S, 4 * ‖x‖ ^ 2 ≤ ‖K x‖ ^ 2)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hgood : ∀ i, i ∉ S → a ≤ t i) (v : E) :
    (a / 4) * ‖v‖ ^ 2 ≤ quadratic (compressedPrecision E t) v := by
  have h := sparse_compressed_coercivity E S K 16 4 a (by norm_num) (by norm_num)
    ha hker hupper hlower t ht hgood v
  convert h using 1 <;> ring

theorem cubical_small_component_coercivity
    (E : Submodule ℝ (EuclideanSpace ℝ ι)) (S : Finset ι)
    (K : EuclideanSpace ℝ ι →ₗ[ℝ] V) (r a : ℝ)
    (hra : (r = 2 ∧ a = 1 / 20) ∨ (r = 3 ∧ a = 3 / 40) ∨ (r = 4 ∧ a = 3 / 20))
    (hker : ∀ x ∈ E, K x = 0)
    (hupper : ∀ x, ‖K x‖ ^ 2 ≤ 16 * ‖x‖ ^ 2)
    (hlower : ∀ x ∈ coordinateSubspace S, (5 - r) * ‖x‖ ^ 2 ≤ ‖K x‖ ^ 2)
    (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (hgood : ∀ i, i ∉ S → a ≤ t i) (v : E) :
    (3 / 320 : ℝ) * ‖v‖ ^ 2 ≤ quadratic (compressedPrecision E t) v := by
  have ha : 0 ≤ a := by rcases hra with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have hr : 5 - r ≤ 16 := by rcases hra with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have h := sparse_compressed_coercivity E S K 16 (5 - r) a (by norm_num) hr ha
    hker hupper hlower t ht hgood v
  have he : a * (5 - r) / 16 = 3 / 320 := by
    rcases hra with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  rwa [he] at h

end
end RecognitionPhysics.Derivation.Foundation.WilsonSparseCovarianceBound
