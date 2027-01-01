import RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.WilsonNativeClippingComparison

open scoped BigOperators InnerProductSpace
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def weightedBilinear (T : ι → ℝ) (coordinates : E →ₗ[ℝ] (ι → ℝ))
    (x y : E) : ℝ :=
  ∑ i, T i * (coordinates x i) * (coordinates y i)

def weightedQuadratic (T : ι → ℝ) (coordinates : E →ₗ[ℝ] (ι → ℝ))
    (x : E) : ℝ :=
  ∑ i, T i * (coordinates x i) ^ 2

def weightedClippingError (T T₀ : ι → ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (v v₀ : E) : ℝ :=
  ∑ i, (Real.sqrt (T i) * coordinates v i -
    Real.sqrt (T₀ i) * coordinates v₀ i) ^ 2

private theorem weightedBilinear_self (T : ι → ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (x : E) :
    weightedBilinear T coordinates x x = weightedQuadratic T coordinates x := by
  unfold weightedBilinear weightedQuadratic
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem weightedBilinear_symm (T : ι → ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (x y : E) :
    weightedBilinear T coordinates x y = weightedBilinear T coordinates y x := by
  unfold weightedBilinear
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem weightedBilinear_sub_right (T : ι → ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (x y z : E) :
    weightedBilinear T coordinates x (y - z) =
      weightedBilinear T coordinates x y - weightedBilinear T coordinates x z := by
  unfold weightedBilinear
  calc
    ∑ i, T i * coordinates x i * coordinates (y - z) i =
        ∑ i, (T i * coordinates x i * coordinates y i -
          T i * coordinates x i * coordinates z i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [map_sub, Pi.sub_apply]
      ring
    _ = (∑ i, T i * coordinates x i * coordinates y i) -
        (∑ i, T i * coordinates x i * coordinates z i) := by
      rw [Finset.sum_sub_distrib]

private theorem weightedBilinear_sub_sub (T : ι → ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (x z : E) :
    weightedBilinear T coordinates (x - z) (x - z) =
      weightedBilinear T coordinates x x -
        weightedBilinear T coordinates x z -
        weightedBilinear T coordinates z x +
        weightedBilinear T coordinates z z := by
  unfold weightedBilinear
  calc
    ∑ i, T i * coordinates (x - z) i * coordinates (x - z) i =
        ∑ i, (T i * coordinates x i * coordinates x i -
          T i * coordinates x i * coordinates z i -
          T i * coordinates z i * coordinates x i +
          T i * coordinates z i * coordinates z i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [map_sub, Pi.sub_apply]
      ring
    _ = (∑ i, T i * coordinates x i * coordinates x i) -
        (∑ i, T i * coordinates x i * coordinates z i) -
        (∑ i, T i * coordinates z i * coordinates x i) +
        (∑ i, T i * coordinates z i * coordinates z i) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib]

private theorem weightedQuadratic_nonneg (T : ι → ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (x : E)
    (hT : ∀ i, 0 ≤ T i) :
    0 ≤ weightedQuadratic T coordinates x := by
  unfold weightedQuadratic
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hT i) (sq_nonneg _)

private theorem scalar_sqrt_difference_sq_le
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ b - a := by
  have hb : 0 ≤ b := ha.trans hab
  have hsa : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
  have hsb : 0 ≤ Real.sqrt b := Real.sqrt_nonneg _
  have hle : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hsq_a : (Real.sqrt a) ^ 2 = a := by
    simpa using Real.sq_sqrt ha
  have hsq_b : (Real.sqrt b) ^ 2 = b := by
    simpa using Real.sq_sqrt hb
  nlinarith

private theorem scalar_clipping_decomposition
    {t t₀ v v₀ : ℝ} (ht : 0 ≤ t) :
    (Real.sqrt t * v - Real.sqrt t₀ * v₀) ^ 2 ≤
      2 * (t * (v - v₀) ^ 2) +
        2 * ((Real.sqrt t - Real.sqrt t₀) ^ 2 * v₀ ^ 2) := by
  have hsplit : Real.sqrt t * v - Real.sqrt t₀ * v₀ =
      Real.sqrt t * (v - v₀) + (Real.sqrt t - Real.sqrt t₀) * v₀ := by
    ring
  have hsq : (Real.sqrt t) ^ 2 = t := by
    simpa using Real.sq_sqrt ht
  calc
    (Real.sqrt t * v - Real.sqrt t₀ * v₀) ^ 2 =
        (Real.sqrt t * (v - v₀) +
          (Real.sqrt t - Real.sqrt t₀) * v₀) ^ 2 := by rw [hsplit]
    _ ≤ 2 * (Real.sqrt t * (v - v₀)) ^ 2 +
        2 * ((Real.sqrt t - Real.sqrt t₀) * v₀) ^ 2 := by
      nlinarith [sq_nonneg (Real.sqrt t * (v - v₀) -
        (Real.sqrt t - Real.sqrt t₀) * v₀)]
    _ = 2 * (t * (v - v₀) ^ 2) +
        2 * ((Real.sqrt t - Real.sqrt t₀) ^ 2 * v₀ ^ 2) := by
      rw [mul_pow, hsq]
      ring

theorem weightedClippingError_nonneg (T T₀ : ι → ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (v v₀ : E) :
    0 ≤ weightedClippingError T T₀ coordinates v v₀ := by
  unfold weightedClippingError
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem weighted_clipping_error_le_two_energy_gap
    (T T₀ : ι → ℝ) (coordinates : E →ₗ[ℝ] (ι → ℝ)) (H v v₀ : E)
    (hT : ∀ i, 0 ≤ T i)
    (hTT₀ : ∀ i, T i ≤ T₀ i)
    (hGalerkin : ∀ w, weightedBilinear T coordinates v w = ⟪H, w⟫_ℝ)
    (hGalerkin₀ : ∀ w, weightedBilinear T₀ coordinates v₀ w = ⟪H, w⟫_ℝ) :
    weightedClippingError T T₀ coordinates v v₀ ≤
      2 * ⟪H, v - v₀⟫_ℝ := by
  have hscalar (i : ι) :
      (Real.sqrt (T i) * coordinates v i -
        Real.sqrt (T₀ i) * coordinates v₀ i) ^ 2 ≤
        2 * (T i * (coordinates (v - v₀) i) ^ 2) +
          2 * ((Real.sqrt (T i) - Real.sqrt (T₀ i)) ^ 2 *
            (coordinates v₀ i) ^ 2) := by
    simpa only [map_sub, Pi.sub_apply] using
      (scalar_clipping_decomposition (t := T i) (t₀ := T₀ i)
        (v := coordinates v i) (v₀ := coordinates v₀ i) (hT i))
  have hsum :
      weightedClippingError T T₀ coordinates v v₀ ≤
        2 * weightedQuadratic T coordinates (v - v₀) +
          2 * ∑ i, (Real.sqrt (T i) - Real.sqrt (T₀ i)) ^ 2 *
            (coordinates v₀ i) ^ 2 := by
    unfold weightedClippingError
    calc
      ∑ i, (Real.sqrt (T i) * coordinates v i -
          Real.sqrt (T₀ i) * coordinates v₀ i) ^ 2 ≤
          ∑ i, (2 * (T i * (coordinates (v - v₀) i) ^ 2) +
            2 * ((Real.sqrt (T i) - Real.sqrt (T₀ i)) ^ 2 *
              (coordinates v₀ i) ^ 2)) :=
        Finset.sum_le_sum fun i _ => hscalar i
      _ = 2 * weightedQuadratic T coordinates (v - v₀) +
          2 * ∑ i, (Real.sqrt (T i) - Real.sqrt (T₀ i)) ^ 2 *
            (coordinates v₀ i) ^ 2 := by
        unfold weightedQuadratic
        rw [Finset.sum_add_distrib]
        simp only [Finset.mul_sum]

  have hroot (i : ι) :
      (Real.sqrt (T i) - Real.sqrt (T₀ i)) ^ 2 ≤ T₀ i - T i :=
    scalar_sqrt_difference_sq_le (hT i) (hTT₀ i)
  have hsum_root :
      ∑ i, (Real.sqrt (T i) - Real.sqrt (T₀ i)) ^ 2 *
          (coordinates v₀ i) ^ 2 ≤
        ∑ i, (T₀ i - T i) * (coordinates v₀ i) ^ 2 := by
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hroot i) (sq_nonneg _)

  have hcross :
      weightedBilinear T coordinates v v₀ =
        weightedBilinear T₀ coordinates v₀ v₀ := by
    rw [hGalerkin v₀, ← hGalerkin₀ v₀]

  have hgap :
      ⟪H, v - v₀⟫_ℝ =
        weightedQuadratic T coordinates v -
          weightedQuadratic T₀ coordinates v₀ := by
    calc
      ⟪H, v - v₀⟫_ℝ = weightedBilinear T coordinates v (v - v₀) :=
        (hGalerkin (v - v₀)).symm
      _ = weightedBilinear T coordinates v v -
          weightedBilinear T coordinates v v₀ :=
        weightedBilinear_sub_right T coordinates v v v₀
      _ = weightedQuadratic T coordinates v -
          weightedQuadratic T₀ coordinates v₀ := by
        rw [weightedBilinear_self, hcross, weightedBilinear_self]

  have hdiag :
      ∑ i, (T₀ i - T i) * (coordinates v₀ i) ^ 2 =
        weightedQuadratic T₀ coordinates v₀ -
          weightedQuadratic T coordinates v₀ := by
    unfold weightedQuadratic
    calc
      ∑ i, (T₀ i - T i) * (coordinates v₀ i) ^ 2 =
          ∑ i, (T₀ i * (coordinates v₀ i) ^ 2 -
            T i * (coordinates v₀ i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i, T₀ i * (coordinates v₀ i) ^ 2) -
          (∑ i, T i * (coordinates v₀ i) ^ 2) := by
        rw [Finset.sum_sub_distrib]

  have henergy :
      weightedQuadratic T coordinates (v - v₀) +
          ∑ i, (T₀ i - T i) * (coordinates v₀ i) ^ 2 =
        ⟪H, v - v₀⟫_ℝ := by
    rw [hgap, hdiag]
    rw [← weightedBilinear_self T coordinates v,
      ← weightedBilinear_self T₀ coordinates v₀,
      ← weightedBilinear_self T coordinates v₀,
      ← weightedBilinear_self T coordinates (v - v₀)]
    rw [weightedBilinear_sub_sub, weightedBilinear_symm T coordinates v₀ v,
      hcross]
    ring

  have hdiag_nonneg :
      0 ≤ ∑ i, (T₀ i - T i) * (coordinates v₀ i) ^ 2 := by
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (hTT₀ i)) (sq_nonneg _)
  have hfirst_le : weightedQuadratic T coordinates (v - v₀) ≤
      ⟪H, v - v₀⟫_ℝ := by
    linarith [henergy, hdiag_nonneg]
  nlinarith [hsum, hsum_root, hfirst_le]

theorem inverse_galerkin_equations
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E)
    (hA : StrictPositive A) (coordinates : E →ₗ[ℝ] (ι → ℝ))
    (T : ι → ℝ) (H : E)
    (hform : ∀ y w, weightedBilinear T coordinates y w = ⟪w, A y⟫_ℝ) :
    ∀ w, weightedBilinear T coordinates (inverse A hA H) w = ⟪H, w⟫_ℝ := by
  intro w
  rw [hform, inverse_equation]
  exact real_inner_comm _ _

theorem inverse_weighted_clipping_error_le_two_energy_gap
    [FiniteDimensional ℝ E]
    (A A₀ : E →ₗ[ℝ] E) (hA : StrictPositive A) (hA₀ : StrictPositive A₀)
    (T T₀ : ι → ℝ) (coordinates : E →ₗ[ℝ] (ι → ℝ)) (H : E)
    (hT : ∀ i, 0 ≤ T i) (hTT₀ : ∀ i, T i ≤ T₀ i)
    (hform : ∀ y w, weightedBilinear T coordinates y w = ⟪w, A y⟫_ℝ)
    (hform₀ : ∀ y w, weightedBilinear T₀ coordinates y w = ⟪w, A₀ y⟫_ℝ) :
    weightedClippingError T T₀ coordinates (inverse A hA H) (inverse A₀ hA₀ H) ≤
      2 * ⟪H, inverse A hA H - inverse A₀ hA₀ H⟫_ℝ := by
  apply weighted_clipping_error_le_two_energy_gap T T₀ coordinates H
    (inverse A hA H) (inverse A₀ hA₀ H) hT hTT₀
  · exact inverse_galerkin_equations A hA coordinates T H hform
  · exact inverse_galerkin_equations A₀ hA₀ coordinates T₀ H hform₀

end
end RecognitionPhysics.Derivation.Foundation.WilsonNativeClippingComparison
