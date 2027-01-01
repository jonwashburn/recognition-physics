import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowActionError

open NativeSelfAdjointFlowLimit NativeSelfAdjointFlowGroup
open NativeSelfAdjointFlowContinuity NativeSelfAdjointFlowGenerator
open NativeSelfAdjointRegularization
open Set
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E]

def exactActionQuotient (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : E) : E :=
  (-Complex.I) • (((t⁻¹ : ℝ) : ℂ) •
    (unitaryFlow A hA t x - x))

def boundedActionQuotient (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t : ℝ) (x : E) : E :=
  (-Complex.I) • (((t⁻¹ : ℝ) : ℂ) •
    (approximateFlow A hA n t x - x))

theorem boundedActionQuotient_sub_exact_norm_le
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t : ℝ) (ht : t ≠ 0) (x : A.domain) :
    ‖boundedActionQuotient A hA n t (x : E) -
        exactActionQuotient A hA t (x : E)‖ ≤
      dist (approximation A hA n (x : E)) (A x) := by
  have hf :
      ‖approximateFlow A hA n t (x : E) -
          unitaryFlow A hA t (x : E)‖ ≤
        |t| * ‖approximation A hA n (x : E) - A x‖ := by
    simpa only [dist_eq_norm] using unitaryFlow_error_domain A hA n t x
  have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
  have heq :
      boundedActionQuotient A hA n t (x : E) -
          exactActionQuotient A hA t (x : E) =
        (-Complex.I) • (((t⁻¹ : ℝ) : ℂ) •
          (approximateFlow A hA n t (x : E) -
            unitaryFlow A hA t (x : E))) := by
    simp only [boundedActionQuotient, exactActionQuotient]
    module
  rw [heq, norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_inv]
  calc
    |t|⁻¹ * ‖approximateFlow A hA n t (x : E) -
        unitaryFlow A hA t (x : E)‖ ≤
        |t|⁻¹ * (|t| *
          ‖approximation A hA n (x : E) - A x‖) :=
      mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr (abs_nonneg t))
    _ = ‖approximation A hA n (x : E) - A x‖ := by
      rw [← mul_assoc, inv_mul_cancel₀ habs, one_mul]
    _ = dist (approximation A hA n (x : E)) (A x) := by
      rw [dist_eq_norm]

theorem boundedActionQuotient_error_decomposition
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t : ℝ) (ht : t ≠ 0) (x : A.domain) :
    ‖boundedActionQuotient A hA n t (x : E) - A x‖ ≤
      dist (approximation A hA n (x : E)) (A x) +
        ‖exactActionQuotient A hA t (x : E) - A x‖ := by
  calc
    ‖boundedActionQuotient A hA n t (x : E) - A x‖ ≤
        ‖boundedActionQuotient A hA n t (x : E) -
          exactActionQuotient A hA t (x : E)‖ +
        ‖exactActionQuotient A hA t (x : E) - A x‖ := by
      have h := norm_add_le
        (boundedActionQuotient A hA n t (x : E) -
          exactActionQuotient A hA t (x : E))
        (exactActionQuotient A hA t (x : E) - A x)
      have heq :
          (boundedActionQuotient A hA n t (x : E) -
              exactActionQuotient A hA t (x : E)) +
            (exactActionQuotient A hA t (x : E) - A x) =
          boundedActionQuotient A hA n t (x : E) - A x := by
        abel
      rw [← heq]
      exact h
    _ ≤ dist (approximation A hA n (x : E)) (A x) +
        ‖exactActionQuotient A hA t (x : E) - A x‖ :=
      add_le_add
        (boundedActionQuotient_sub_exact_norm_le A hA n t ht x)
        le_rfl

theorem unitaryFlow_displacement_bound_domain
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : A.domain) (t : ℝ) :
    ‖unitaryFlow A hA t (x : E) - (x : E)‖ ≤ |t| * ‖A x‖ := by
  have hb (s : ℝ) :
      ‖Complex.I • unitaryFlow A hA s (A x)‖ ≤ ‖A x‖ := by
    rw [norm_smul, Complex.norm_I, one_mul,
      (unitaryFlow A hA s).norm_map]
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) =>
      (unitaryFlow_derivative A hA s x).hasDerivWithinAt)
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => hb s)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [unitaryFlow_zero, sub_zero, Real.norm_eq_abs, mul_comm] using he

theorem unitaryFlow_euler_remainder_le
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : A.domain) (hx : A x ∈ A.domain) (t : ℝ) :
    ‖unitaryFlow A hA t (x : E) -
        ((x : E) + t • (Complex.I • A x))‖ ≤
      |t| ^ 2 * ‖A ⟨A x, hx⟩‖ := by
  let y : A.domain := ⟨A x, hx⟩
  have htime (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) t) : |s| ≤ |t| := by
    simpa only [sub_zero] using (abs_sub_left_of_mem_uIcc hs)
  have hG (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) t) :
      HasDerivWithinAt
        (fun r : ℝ => unitaryFlow A hA r (x : E) -
          r • (Complex.I • A x))
        (Complex.I • unitaryFlow A hA s (A x) -
          Complex.I • A x)
        (Set.uIcc (0 : ℝ) t) s := by
    simpa only [one_smul] using
      ((unitaryFlow_derivative A hA s x).sub
        ((hasDerivAt_id' s).smul_const (Complex.I • A x))).hasDerivWithinAt
  have hGbound (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) t) :
      ‖Complex.I • unitaryFlow A hA s (A x) -
          Complex.I • A x‖ ≤ |t| * ‖A y‖ := by
    rw [← smul_sub, norm_smul, Complex.norm_I, one_mul]
    exact (unitaryFlow_displacement_bound_domain A hA y s).trans
      (mul_le_mul_of_nonneg_right (htime s hs) (norm_nonneg _))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    hG hGbound (convex_uIcc (0 : ℝ) t) left_mem_uIcc right_mem_uIcc
  calc
    ‖unitaryFlow A hA t (x : E) -
        ((x : E) + t • (Complex.I • A x))‖ =
        ‖(fun r : ℝ => unitaryFlow A hA r (x : E) -
            r • (Complex.I • A x)) t -
          (fun r : ℝ => unitaryFlow A hA r (x : E) -
            r • (Complex.I • A x)) 0‖ := by
      have heq :
          (fun r : ℝ => unitaryFlow A hA r (x : E) -
            r • (Complex.I • A x)) t -
          (fun r : ℝ => unitaryFlow A hA r (x : E) -
            r • (Complex.I • A x)) 0 =
          unitaryFlow A hA t (x : E) -
            ((x : E) + t • (Complex.I • A x)) := by
        simp only [zero_smul, unitaryFlow_zero, sub_zero]
        abel
      rw [heq]
    _ ≤ (|t| * ‖A y‖) * ‖t - 0‖ := h
    _ = |t| ^ 2 * ‖A ⟨A x, hx⟩‖ := by
      simp only [sub_zero, Real.norm_eq_abs, y]
      ring

theorem exactActionQuotient_error_bound
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (ht : t ≠ 0) (x : A.domain) (hx : A x ∈ A.domain) :
    ‖exactActionQuotient A hA t (x : E) - A x‖ ≤
      |t| * ‖A ⟨A x, hx⟩‖ := by
  have hr := unitaryFlow_euler_remainder_le A hA x hx t
  have habs : |t| ≠ 0 := abs_ne_zero.mpr ht
  have heq :
      exactActionQuotient A hA t (x : E) - A x =
        (-Complex.I) • (((t⁻¹ : ℝ) : ℂ) •
          (unitaryFlow A hA t (x : E) -
            ((x : E) + t • (Complex.I • A x)))) := by
    simp only [exactActionQuotient]
    match_scalars
    all_goals ring_nf
    all_goals simp [Complex.I_sq, ht]
  rw [heq, norm_smul, norm_smul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_inv]
  calc
    |t|⁻¹ * ‖unitaryFlow A hA t (x : E) -
        ((x : E) + (t : ℂ) • (Complex.I • A x))‖ ≤
        |t|⁻¹ * (|t| ^ 2 * ‖A ⟨A x, hx⟩‖) :=
      mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (abs_nonneg t))
    _ = |t| * ‖A ⟨A x, hx⟩‖ := by
      rw [pow_two]
      field_simp [habs]

theorem boundedActionQuotient_error_bound
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (n : ℕ) (t : ℝ) (ht : t ≠ 0) (x : A.domain) (hx : A x ∈ A.domain) :
    ‖boundedActionQuotient A hA n t (x : E) - A x‖ ≤
      (|scale n|⁻¹ + |t|) * ‖A ⟨A x, hx⟩‖ := by
  have hd := boundedActionQuotient_error_decomposition A hA n t ht x
  have hr :
      dist (approximation A hA n (x : E)) (A x) ≤
        |scale n|⁻¹ * ‖A ⟨A x, hx⟩‖ := by
    simpa only [approximation, dist_eq_norm] using
      regularized_error_bound A hA (scale n) (ne_of_gt (scale_pos n)) x hx
  have ht' := exactActionQuotient_error_bound A hA t ht x hx
  calc
    _ ≤ dist (approximation A hA n (x : E)) (A x) +
        ‖exactActionQuotient A hA t (x : E) - A x‖ := hd
    _ ≤ |scale n|⁻¹ * ‖A ⟨A x, hx⟩‖ +
        |t| * ‖A ⟨A x, hx⟩‖ := add_le_add hr ht'
    _ = (|scale n|⁻¹ + |t|) * ‖A ⟨A x, hx⟩‖ := by ring

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowActionError
