import RecognitionPhysics.Derivation.Foundation.WilsonNativeClippingComparison
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.WilsonNativeClippingGap

open scoped BigOperators InnerProductSpace
open RecognitionPhysics.Derivation.Foundation.WilsonConditionalInverseComparison
open RecognitionPhysics.Derivation.Foundation.WilsonNativeClippingComparison
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def lowInverseQuadratic (T : ι → ℝ) (a : ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (x : E) : ℝ :=
  ∑ i, (if T i < a then (T i)⁻¹ *
    (coordinates x i) ^ 2 else 0)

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

private theorem weightedQuadratic_delta_decomp
    (T T₀ delta : ι → ℝ) (coordinates : E →ₗ[ℝ] (ι → ℝ)) (x : E)
    (hdelta : ∀ i, T₀ i = T i + delta i) :
    weightedQuadratic T₀ coordinates x =
      weightedQuadratic T coordinates x +
        ∑ i, delta i * (coordinates x i) ^ 2 := by
  unfold weightedQuadratic
  calc
    ∑ i, T₀ i * (coordinates x i) ^ 2 =
        ∑ i, (T i * (coordinates x i) ^ 2 +
          delta i * (coordinates x i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hdelta i]
      ring
    _ = weightedQuadratic T coordinates x +
        ∑ i, delta i * (coordinates x i) ^ 2 := by
      rw [Finset.sum_add_distrib]
      rfl

private theorem weightedBilinear_self (T : ι → ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (x : E) :
    weightedBilinear T coordinates x x = weightedQuadratic T coordinates x := by
  unfold weightedBilinear weightedQuadratic
  apply Finset.sum_congr rfl
  intro i hi
  ring

private theorem young_coordinate
    {t delta x y : ℝ} (ht : 0 < t) :
    delta * x * y ≤
      (t * y ^ 2 + delta ^ 2 / t * x ^ 2) / 2 := by
  apply (le_div_iff₀ (show 0 < (2 : ℝ) by norm_num)).2
  have hs : 0 ≤ (t * y - delta * x) ^ 2 := sq_nonneg _
  field_simp [ne_of_gt ht]
  nlinarith

private theorem young_sum
    (T delta : ι → ℝ) (coordinates : E →ₗ[ℝ] (ι → ℝ))
    (v₀ d : E) (hT : ∀ i, 0 < T i) :
    (∑ i, delta i * coordinates v₀ i * coordinates d i) ≤
      (weightedQuadratic T coordinates d +
        ∑ i, delta i ^ 2 / T i * (coordinates v₀ i) ^ 2) / 2 := by
  have h :
      (∑ i, delta i * coordinates v₀ i * coordinates d i) ≤
        ∑ i, (T i * (coordinates d i) ^ 2 +
          delta i ^ 2 / T i * (coordinates v₀ i) ^ 2) / 2 := by
    exact Finset.sum_le_sum (fun i _ =>
      young_coordinate (t := T i) (delta := delta i)
        (x := coordinates v₀ i) (y := coordinates d i) (hT i))
  calc
    ∑ i, delta i * coordinates v₀ i * coordinates d i ≤
        ∑ i, (T i * (coordinates d i) ^ 2 +
          delta i ^ 2 / T i * (coordinates v₀ i) ^ 2) / 2 := h
    _ = (weightedQuadratic T coordinates d +
        ∑ i, delta i ^ 2 / T i * (coordinates v₀ i) ^ 2) / 2 := by
      unfold weightedQuadratic
      calc
        (∑ i, (T i * (coordinates d i) ^ 2 +
            delta i ^ 2 / T i * (coordinates v₀ i) ^ 2) / 2) =
            (∑ i, (T i * (coordinates d i) ^ 2 +
              delta i ^ 2 / T i * (coordinates v₀ i) ^ 2)) / 2 := by
          rw [Finset.sum_div]
        _ = (∑ i, T i * (coordinates d i) ^ 2 +
            ∑ i, delta i ^ 2 / T i * (coordinates v₀ i) ^ 2) / 2 := by
          rw [Finset.sum_add_distrib]

private theorem low_coefficient_bound
    {t delta a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hdelta : delta = if t < a then a - t else 0) :
    delta ^ 2 / t + delta ≤ if t < a then a ^ 2 / t else 0 := by
  by_cases hlow : t < a
  · rw [hdelta]
    simp only [if_pos hlow]
    field_simp [ne_of_gt ht]
    nlinarith
  · rw [hdelta]
    simp only [if_neg hlow]
    norm_num

theorem galerkin_clipping_gap_le
    (T T₀ delta : ι → ℝ) (a : ℝ)
    (coordinates : E →ₗ[ℝ] (ι → ℝ)) (H v v₀ : E)
    (hT : ∀ i, 0 < T i) (ha : 0 < a)
    (hdelta_nonneg : ∀ i, 0 ≤ delta i)
    (hdelta : ∀ i, delta i = if T i < a then a - T i else 0)
    (hT₀ : ∀ i, T₀ i = T i + delta i)
    (hGalerkin : ∀ w, weightedBilinear T coordinates v w = ⟪H, w⟫_ℝ)
    (hGalerkin₀ : ∀ w, weightedBilinear T₀ coordinates v₀ w = ⟪H, w⟫_ℝ) :
    0 ≤ ⟪H, v - v₀⟫_ℝ ∧
      ⟪H, v - v₀⟫_ℝ ≤ a ^ 2 * lowInverseQuadratic T a coordinates v₀ := by
  have hcross :
      weightedBilinear T coordinates v v₀ =
        weightedBilinear T₀ coordinates v₀ v₀ := by
    rw [hGalerkin v₀, ← hGalerkin₀ v₀]
  have hcross_delta :
      weightedBilinear T coordinates v v₀ =
        weightedBilinear T coordinates v₀ v₀ +
          ∑ i, delta i * (coordinates v₀ i) ^ 2 := by
    calc
      weightedBilinear T coordinates v v₀ =
          weightedBilinear T₀ coordinates v₀ v₀ := hcross
      _ = weightedQuadratic T₀ coordinates v₀ :=
        weightedBilinear_self T₀ coordinates v₀
      _ = weightedQuadratic T coordinates v₀ +
          ∑ i, delta i * (coordinates v₀ i) ^ 2 :=
        weightedQuadratic_delta_decomp T T₀ delta coordinates v₀ hT₀
      _ = weightedBilinear T coordinates v₀ v₀ +
          ∑ i, delta i * (coordinates v₀ i) ^ 2 := by
        rw [weightedBilinear_self]
  have hgap :
      ⟪H, v - v₀⟫_ℝ =
        weightedBilinear T coordinates (v - v₀) (v - v₀) +
          ∑ i, delta i * (coordinates v₀ i) ^ 2 := by
    calc
      ⟪H, v - v₀⟫_ℝ =
          weightedBilinear T coordinates v (v - v₀) :=
        (hGalerkin (v - v₀)).symm
      _ = weightedBilinear T coordinates v v -
          weightedBilinear T coordinates v v₀ :=
        weightedBilinear_sub_right T coordinates v v v₀
      _ = weightedBilinear T coordinates v v -
          weightedBilinear T₀ coordinates v₀ v₀ := by rw [hcross]
      _ = weightedBilinear T coordinates (v - v₀) (v - v₀) +
          ∑ i, delta i * (coordinates v₀ i) ^ 2 := by
        rw [weightedBilinear_sub_sub,
          weightedBilinear_symm T coordinates v₀ v,
          ← hcross, hcross_delta]
        ring
  let d : E := v - v₀
  have hsource :
      weightedBilinear T coordinates d d =
        ∑ i, delta i * coordinates v₀ i * coordinates d i := by
    have hd := hGalerkin₀ d
    have ht := hGalerkin d
    have hdiff :
        weightedBilinear T coordinates v d =
          weightedBilinear T₀ coordinates v₀ d := by
      rw [hGalerkin d, ← hGalerkin₀ d]
    calc
      weightedBilinear T coordinates d d =
          weightedBilinear T coordinates v d -
            weightedBilinear T coordinates v₀ d := by
        change weightedBilinear T coordinates (v - v₀) (v - v₀) =
          weightedBilinear T coordinates v (v - v₀) -
            weightedBilinear T coordinates v₀ (v - v₀)
        rw [weightedBilinear_sub_sub,
          weightedBilinear_sub_right T coordinates v v v₀,
          weightedBilinear_sub_right T coordinates v₀ v v₀]
        ring
      _ = weightedBilinear T₀ coordinates v₀ d -
            weightedBilinear T coordinates v₀ d := by rw [hdiff]
      _ = ∑ i, (T₀ i * coordinates v₀ i * coordinates d i -
          T i * coordinates v₀ i * coordinates d i) := by
        unfold weightedBilinear
        rw [Finset.sum_sub_distrib]
      _ = ∑ i, delta i * coordinates v₀ i * coordinates d i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hT₀ i]
        ring
  have hyoung := young_sum T delta coordinates v₀ d hT
  have hself_nonneg : 0 ≤ weightedBilinear T coordinates d d := by
    rw [weightedBilinear_self]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hT i)) (sq_nonneg _)
  have hquad_bound :
      weightedBilinear T coordinates d d ≤
        ∑ i, delta i ^ 2 / T i * (coordinates v₀ i) ^ 2 := by
    have hyoung' := hyoung
    rw [← hsource, weightedBilinear_self] at hyoung'
    nlinarith
  have hcoeff : ∀ i,
      delta i ^ 2 / T i + delta i ≤
        if T i < a then a ^ 2 / T i else 0 := by
    intro i
    exact low_coefficient_bound (hT i) ha (hdelta i)
  have hsum_coeff :
      (∑ i, delta i ^ 2 / T i * (coordinates v₀ i) ^ 2) +
          (∑ i, delta i * (coordinates v₀ i) ^ 2) ≤
        ∑ i, (if T i < a then a ^ 2 / T i else 0) *
          (coordinates v₀ i) ^ 2 := by
    calc
      (∑ i, delta i ^ 2 / T i * (coordinates v₀ i) ^ 2) +
          (∑ i, delta i * (coordinates v₀ i) ^ 2) =
          ∑ i, (delta i ^ 2 / T i + delta i) *
            (coordinates v₀ i) ^ 2 := by
        calc
          (∑ i, delta i ^ 2 / T i * (coordinates v₀ i) ^ 2) +
              (∑ i, delta i * (coordinates v₀ i) ^ 2) =
              ∑ i, (delta i ^ 2 / T i * (coordinates v₀ i) ^ 2 +
                delta i * (coordinates v₀ i) ^ 2) := by
            rw [Finset.sum_add_distrib]
          _ = ∑ i, (delta i ^ 2 / T i + delta i) *
              (coordinates v₀ i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ ≤ ∑ i, (if T i < a then a ^ 2 / T i else 0) *
          (coordinates v₀ i) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (hcoeff i) (sq_nonneg _)
  constructor
  · rw [hgap]
    have hfirst : 0 ≤ weightedBilinear T coordinates (v - v₀) (v - v₀) := by
      rw [weightedBilinear_self]
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (le_of_lt (hT i)) (sq_nonneg _)
    exact add_nonneg hfirst (Finset.sum_nonneg fun i _ =>
      mul_nonneg (hdelta_nonneg i) (sq_nonneg _))
  · rw [hgap]
    have hsum_gap :
        weightedBilinear T coordinates d d +
            ∑ i, delta i * (coordinates v₀ i) ^ 2 ≤
          ∑ i, (if T i < a then a ^ 2 / T i else 0) *
            (coordinates v₀ i) ^ 2 := by
      nlinarith [hquad_bound, hsum_coeff]
    calc
      weightedBilinear T coordinates (v - v₀) (v - v₀) +
          ∑ i, delta i * (coordinates v₀ i) ^ 2 ≤
        ∑ i, (if T i < a then a ^ 2 / T i else 0) *
          (coordinates v₀ i) ^ 2 := hsum_gap
      _ = a ^ 2 * lowInverseQuadratic T a coordinates v₀ := by
        unfold lowInverseQuadratic
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hlow : T i < a <;> simp [hlow] <;> ring

end
end RecognitionPhysics.Derivation.Foundation.WilsonNativeClippingGap
