import RecognitionPhysics.Foundation.NativeSelfAdjointResolvent

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointRegularization

open RecognitionPhysics.Foundation.NativeSelfAdjointResolvent
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem resolvent_pairing (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x y : E) :
    inner ℂ (resolvent A hA r hr x) y =
      inner ℂ x (resolvent A hA (-r) (neg_ne_zero.mpr hr) y) := by
  let u := inverseDomain A hA r hr x
  let v := inverseDomain A hA (-r) (neg_ne_zero.mpr hr) y
  have hx : A u + (Complex.I * (r : ℂ)) • (u : E) = x := shift_resolvent A hA r hr x
  have hy : A v + (Complex.I * ((-r : ℝ) : ℂ)) • (v : E) = y :=
    shift_resolvent A hA (-r) (neg_ne_zero.mpr hr) y
  change inner ℂ (u : E) y = inner ℂ x (v : E)
  calc
    inner ℂ (u : E) y = inner ℂ (u : E)
        (A v + (Complex.I * ((-r : ℝ) : ℂ)) • (v : E)) := congrArg _ hy.symm
    _ = inner ℂ (A u + (Complex.I * (r : ℂ)) • (u : E)) (v : E) := by
      rw [inner_add_right, inner_add_left, inner_smul_left, inner_smul_right,
        symmetric A hA u v, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_neg, mul_neg, neg_mul]
      ring
    _ = _ := congrArg (fun z : E => inner ℂ z (v : E)) hx

def normalized (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : E →L[ℂ] E :=
  (Complex.I * (r : ℂ)) • resolvent A hA r hr

theorem normalized_apply (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : E) :
    normalized A hA r hr x = (Complex.I * (r : ℂ)) • resolvent A hA r hr x := rfl

theorem normalized_contraction (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : E) : ‖normalized A hA r hr x‖ ≤ ‖x‖ := by
  rw [normalized_apply, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have h := mul_le_mul_of_nonneg_left (resolvent_bound A hA r hr x) (abs_nonneg r)
  simpa only [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hr), one_mul] using h

theorem normalized_error (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : A.domain) :
    normalized A hA r hr (x : E) - (x : E) = -resolvent A hA r hr (A x) := by
  have h := resolvent_shift A hA r hr x
  rw [map_add, map_smul] at h
  change resolvent A hA r hr (A x) + normalized A hA r hr (x : E) = (x : E) at h
  calc
    _ = normalized A hA r hr (x : E) -
        (resolvent A hA r hr (A x) + normalized A hA r hr (x : E)) :=
      congrArg (fun z : E => normalized A hA r hr (x : E) - z) h.symm
    _ = _ := by abel

theorem normalized_error_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : A.domain) :
    ‖normalized A hA r hr (x : E) - (x : E)‖ ≤ |r|⁻¹ * ‖A x‖ := by
  rw [normalized_error, norm_neg]
  exact resolvent_bound A hA r hr (A x)

theorem normalized_error_near_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : E) (y : A.domain) :
    ‖normalized A hA r hr x - x‖ ≤ 2 * ‖x - (y : E)‖ + |r|⁻¹ * ‖A y‖ := by
  have he : normalized A hA r hr x - x =
      normalized A hA r hr (x - (y : E)) +
      (normalized A hA r hr (y : E) - (y : E)) - (x - (y : E)) := by
    rw [map_sub]; abel
  rw [he]
  calc
    _ ≤ ‖normalized A hA r hr (x - (y : E))‖ +
        ‖normalized A hA r hr (y : E) - (y : E)‖ + ‖x - (y : E)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖x - (y : E)‖ + |r|⁻¹ * ‖A y‖ + ‖x - (y : E)‖ :=
      add_le_add (add_le_add (normalized_contraction A hA r hr _)
        (normalized_error_bound A hA r hr y)) le_rfl
    _ = _ := by ring

def regularized (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : E →L[ℂ] E :=
  ((r ^ 2 / 2 : ℝ) : ℂ) •
    (resolvent A hA r hr + resolvent A hA (-r) (neg_ne_zero.mpr hr))

theorem regularized_apply (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : E) :
    regularized A hA r hr x = ((r ^ 2 / 2 : ℝ) : ℂ) •
      (resolvent A hA r hr x + resolvent A hA (-r) (neg_ne_zero.mpr hr) x) := rfl

theorem regularized_symmetric (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x y : E) :
    inner ℂ (regularized A hA r hr x) y = inner ℂ x (regularized A hA r hr y) := by
  simp only [regularized_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, inner_add_left, inner_add_right]
  rw [resolvent_pairing A hA r hr, resolvent_pairing A hA (-r) (neg_ne_zero.mpr hr)]
  simp only [neg_neg]
  ring

theorem regularized_isSelfAdjoint (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : IsSelfAdjoint (regularized A hA r hr) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  change inner ℂ ((regularized A hA r hr).adjoint x) y = _
  rw [ContinuousLinearMap.adjoint_inner_left, ← regularized_symmetric A hA r hr x y]

theorem regularized_on_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : A.domain) :
    regularized A hA r hr (x : E) = ((1 / 2 : ℝ) : ℂ) •
      (normalized A hA r hr (A x) + normalized A hA (-r) (neg_ne_zero.mpr hr) (A x)) := by
  have hp := resolvent_shift A hA r hr x
  have hm := resolvent_shift A hA (-r) (neg_ne_zero.mpr hr) x
  rw [map_add, map_smul] at hp hm
  have hp' := eq_sub_of_add_eq hp
  have hm' := eq_sub_of_add_eq hm
  simp only [regularized_apply, normalized_apply, hp', hm', Complex.ofReal_neg]
  simp only [smul_add, smul_sub, smul_smul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, mul_neg]
  match_scalars <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem regularized_error_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : A.domain) (hx : A x ∈ A.domain) :
    ‖regularized A hA r hr (x : E) - A x‖ ≤ |r|⁻¹ * ‖A ⟨A x, hx⟩‖ := by
  rw [regularized_on_domain]
  have he : ((1 / 2 : ℝ) : ℂ) •
      (normalized A hA r hr (A x) + normalized A hA (-r) (neg_ne_zero.mpr hr) (A x)) - A x =
    ((1 / 2 : ℝ) : ℂ) • ((normalized A hA r hr (A x) - A x) +
      (normalized A hA (-r) (neg_ne_zero.mpr hr) (A x) - A x)) := by
    push_cast
    module
  rw [he, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hp := normalized_error_bound A hA r hr ⟨A x, hx⟩
  have hm := normalized_error_bound A hA (-r) (neg_ne_zero.mpr hr) ⟨A x, hx⟩
  simp only [abs_neg] at hm
  have ht := norm_add_le (normalized A hA r hr (A x) - A x)
    (normalized A hA (-r) (neg_ne_zero.mpr hr) (A x) - A x)
  nlinarith

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointRegularization
