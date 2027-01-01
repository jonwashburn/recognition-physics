import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

noncomputable section
namespace RecognitionPhysics.Foundation.NativeSelfAdjointResolvent

open LinearPMap
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def shift (A : E →ₗ.[ℂ] E) (r : ℝ) : A.domain →ₗ[ℂ] E :=
  A.toFun + (Complex.I * (r : ℂ)) • A.domain.subtype

omit [CompleteSpace E] in
theorem shift_apply (A : E →ₗ.[ℂ] E) (r : ℝ) (x : A.domain) :
    shift A r x = A x + (Complex.I * (r : ℂ)) • (x : E) := rfl

theorem symmetric (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) : A.IsFormalAdjoint A := by
  have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h

theorem expectation_im_zero (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : A.domain) : (inner ℂ (A x) (x : E)).im = 0 := by
  have h := symmetric A hA x x
  rw [← inner_conj_symm (A x) (x : E)] at h
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  have ho := congrArg Complex.im (symmetric A hA x x)
  linarith

theorem shift_norm_sq (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (x : A.domain) :
    ‖shift A r x‖ ^ 2 = ‖A x‖ ^ 2 + r ^ 2 * ‖(x : E)‖ ^ 2 := by
  rw [shift_apply, norm_add_sq (𝕜 := ℂ)]
  have hc : (inner ℂ (A x) ((Complex.I * (r : ℂ)) • (x : E))).re = 0 := by
    rw [inner_smul_right]
    simp [Complex.mul_re, Complex.mul_im, expectation_im_zero A hA x]
  change ‖A x‖ ^ 2 + 2 * (inner ℂ (A x)
    ((Complex.I * (r : ℂ)) • (x : E))).re +
    ‖(Complex.I * (r : ℂ)) • (x : E)‖ ^ 2 = _
  rw [hc, norm_smul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem shift_coercive (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (x : A.domain) : |r| * ‖(x : E)‖ ≤ ‖shift A r x‖ := by
  apply (sq_le_sq₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow, sq_abs, shift_norm_sq A hA]
  linarith [sq_nonneg ‖A x‖]

theorem operator_le_shift (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (x : A.domain) : ‖A x‖ ≤ ‖shift A r x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [shift_norm_sq A hA]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem norm_le_inv_shift (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : A.domain) :
    ‖(x : E)‖ ≤ |r|⁻¹ * ‖shift A r x‖ := by
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ (abs_pos.mpr hr)).mpr (by
    simpa only [mul_comm] using shift_coercive A hA r x)

theorem shift_injective (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : Function.Injective (shift A r) := by
  intro x y hxy
  have h := norm_le_inv_shift A hA r hr (x - y)
  rw [_root_.map_sub, hxy, sub_self, norm_zero, mul_zero] at h
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _))))

def graphShift (A : E →ₗ.[ℂ] E) (r : ℝ) : A.graph →L[ℂ] E :=
  ((ContinuousLinearMap.snd ℂ E E) +
    (Complex.I * (r : ℂ)) • ContinuousLinearMap.fst ℂ E E).comp A.graph.subtypeL

theorem graphShift_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (p : A.graph) :
    ‖p‖ ≤ (|r|⁻¹ + 1) * ‖graphShift A r p‖ := by
  rcases p with ⟨p, hp⟩
  obtain ⟨x, rfl⟩ := (A.mem_graph_iff').mp hp
  change max ‖(x : E)‖ ‖A x‖ ≤ (|r|⁻¹ + 1) * ‖shift A r x‖
  apply max_le
  · have h := norm_le_inv_shift A hA r hr x
    nlinarith [norm_nonneg (shift A r x)]
  · have h := operator_le_shift A hA r x
    nlinarith [mul_nonneg (inv_nonneg.mpr (abs_nonneg r)) (norm_nonneg (shift A r x))]

theorem value_of_pairing (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (y w : E)
    (hPair : ∀ x : A.domain, inner ℂ w (x : E) = inner ℂ y (A x)) :
    ∃ hy : y ∈ A.domain, A ⟨y, hy⟩ = w := by
  have hAdj : y ∈ A†.domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨w, hPair⟩
  have hValue := LinearPMap.adjoint_apply_eq hA.dense_domain ⟨y, hAdj⟩ hPair
  have ht : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hy : y ∈ A.domain := by simpa only [ht] using hAdj
  have hm : A† ⟨y, hAdj⟩ = A ⟨y, hy⟩ := (le_of_eq ht : A† ≤ A).2 rfl
  exact ⟨hy, hm.symm.trans hValue⟩

theorem shift_surjective (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : Function.Surjective (shift A r) := by
  letI : CompleteSpace A.graph := IsClosed.completeSpace_coe (hs := hA.isClosed)
  let T : A.graph →L[ℂ] E := graphShift A r
  have hanti : AntilipschitzWith ⟨|r|⁻¹ + 1, by positivity⟩ T := by
    apply AntilipschitzWith.of_le_mul_dist
    intro p q
    simpa only [dist_eq_norm, ← _root_.map_sub] using graphShift_bound A hA r hr (p - q)
  letI : CompleteSpace (LinearMap.range T) := hanti.completeSpace_range_clm
  have ho : (LinearMap.range T)ᗮ = ⊥ := by
    apply le_antisymm
    · intro y hy
      have hp : ∀ x : A.domain,
          inner ℂ ((Complex.I * (r : ℂ)) • y) (x : E) = inner ℂ y (A x) := by
        intro x
        have hz := ((LinearMap.range T).mem_orthogonal' y).mp hy
          (T ⟨((x : E), A x), A.mem_graph x⟩) ⟨_, rfl⟩
        change inner ℂ y (A x + (Complex.I * (r : ℂ)) • (x : E)) = 0 at hz
        rw [inner_add_right, inner_smul_right] at hz
        rw [inner_smul_left, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_mul]
        exact (eq_neg_of_add_eq_zero_left hz).symm
      obtain ⟨hyA, hAy⟩ := value_of_pairing A hA y ((Complex.I * (r : ℂ)) • y) hp
      have hc := norm_le_inv_shift A hA (-r) (neg_ne_zero.mpr hr) ⟨y, hyA⟩
      rw [shift_apply, hAy, Complex.ofReal_neg, mul_neg, neg_smul,
        add_neg_cancel, norm_zero, mul_zero] at hc
      exact (Submodule.mem_bot ℂ).mpr (norm_eq_zero.mp (le_antisymm hc (norm_nonneg _)))
    · exact bot_le
  have hs : Function.Surjective T := LinearMap.range_eq_top.mp
    (Submodule.orthogonal_eq_bot_iff.mp ho)
  intro y
  obtain ⟨p, hp⟩ := hs y
  obtain ⟨x, hx⟩ := (A.mem_graph_iff').mp p.property
  refine ⟨x, ?_⟩
  change (p : E × E).2 + (Complex.I * (r : ℂ)) • (p : E × E).1 = y at hp
  rw [← hx] at hp
  exact hp

def shiftEquiv (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : A.domain ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (shift A r) ⟨shift_injective A hA r hr, shift_surjective A hA r hr⟩

def inverseDomain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : E →ₗ[ℂ] A.domain := (shiftEquiv A hA r hr).symm.toLinearMap

theorem shift_inverseDomain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (y : E) : shift A r (inverseDomain A hA r hr y) = y :=
  (shiftEquiv A hA r hr).apply_symm_apply y

theorem inverseDomain_shift (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : A.domain) : inverseDomain A hA r hr (shift A r x) = x :=
  (shiftEquiv A hA r hr).symm_apply_apply x

def resolventLinear (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : E →ₗ[ℂ] E := A.domain.subtype.comp (inverseDomain A hA r hr)

theorem resolventLinear_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (y : E) : ‖resolventLinear A hA r hr y‖ ≤ |r|⁻¹ * ‖y‖ := by
  have h := norm_le_inv_shift A hA r hr (inverseDomain A hA r hr y)
  rwa [shift_inverseDomain] at h

def resolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : E →L[ℂ] E :=
  (resolventLinear A hA r hr).mkContinuous |r|⁻¹ (resolventLinear_bound A hA r hr)

theorem inverseDomain_coe (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (y : E) : (inverseDomain A hA r hr y : E) = resolvent A hA r hr y := rfl

theorem resolvent_mem_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (y : E) : resolvent A hA r hr y ∈ A.domain :=
  (inverseDomain A hA r hr y).property

theorem shift_resolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (y : E) :
    A (inverseDomain A hA r hr y) + (Complex.I * (r : ℂ)) • resolvent A hA r hr y = y :=
  shift_inverseDomain A hA r hr y

theorem resolvent_shift (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (x : A.domain) :
    resolvent A hA r hr (A x + (Complex.I * (r : ℂ)) • (x : E)) = (x : E) :=
  congrArg (fun u : A.domain => (u : E)) (inverseDomain_shift A hA r hr x)

theorem resolvent_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) (y : E) : ‖resolvent A hA r hr y‖ ≤ |r|⁻¹ * ‖y‖ :=
  resolventLinear_bound A hA r hr y

theorem resolvent_opNorm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : r ≠ 0) : ‖resolvent A hA r hr‖ ≤ |r|⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (resolvent_bound A hA r hr)

end RecognitionPhysics.Foundation.NativeSelfAdjointResolvent
