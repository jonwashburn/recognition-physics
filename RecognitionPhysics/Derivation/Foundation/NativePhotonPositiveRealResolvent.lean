import RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCoreAdjoint
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveRealResolvent

open Filter LinearPMap NativePhotonGraphCoreAdjoint
open scoped Topology InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def shiftLinear (A : E →ₗ.[ℂ] E) (r : ℝ) : A.domain →ₗ[ℂ] E :=
  A.toFun + (r : ℂ) • A.domain.subtype

@[simp] theorem shiftLinear_apply (A : E →ₗ.[ℂ] E) (r : ℝ) (x : A.domain) :
    shiftLinear A r x = A x + (r : ℂ) • (x : E) := rfl

theorem shift_coercive (A : E →ₗ.[ℂ] E)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (x : A.domain) :
    r * ‖(x : E)‖ ≤ ‖shiftLinear A r x‖ := by
  have hform : r * ‖(x : E)‖ ^ 2 ≤
      (inner ℂ (x : E) (shiftLinear A r x)).re := by
    rw [shiftLinear_apply, inner_add_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    linarith [hpos x]
  have hc := re_inner_le_norm (𝕜 := ℂ) (x : E) (shiftLinear A r x)
  change (inner ℂ (x : E) (shiftLinear A r x)).re ≤
    ‖(x : E)‖ * ‖shiftLinear A r x‖ at hc
  by_cases hx : (x : E) = 0
  · simp only [hx, norm_zero, mul_zero, norm_nonneg]
  · have hn := norm_pos_iff.mpr hx
    nlinarith

theorem norm_le_inv_shift (A : E →ₗ.[ℂ] E)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (x : A.domain) :
    ‖(x : E)‖ ≤ r⁻¹ * ‖shiftLinear A r x‖ := by
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hr).mpr
  simpa only [mul_comm] using shift_coercive A hpos r hr x

theorem operator_norm_le_shift (A : E →ₗ.[ℂ] E)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 ≤ r) (x : A.domain) :
    ‖A x‖ ≤ ‖shiftLinear A r x‖ := by
  have hl : 0 ≤ (inner ℂ (A x) (x : E)).re := by
    change 0 ≤ RCLike.re (inner ℂ (A x) (x : E))
    rw [inner_re_symm]
    exact hpos x
  have hc : 0 ≤ (inner ℂ (A x) ((r : ℂ) • (x : E))).re := by
    simpa only [inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using mul_nonneg hr hl
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [shiftLinear_apply, norm_add_sq (𝕜 := ℂ)]
  change ‖A x‖ ^ 2 ≤ ‖A x‖ ^ 2 +
    2 * (inner ℂ (A x) ((r : ℂ) • (x : E))).re + ‖(r : ℂ) • (x : E)‖ ^ 2
  nlinarith [sq_nonneg ‖(r : ℂ) • (x : E)‖]

theorem shift_injective (A : E →ₗ.[ℂ] E)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) : Function.Injective (shiftLinear A r) := by
  intro x y hxy
  have hz : shiftLinear A r (x - y) = 0 := by rw [_root_.map_sub, hxy, sub_self]
  have h := shift_coercive A hpos r hr (x - y)
  rw [hz, norm_zero] at h
  have hn : ‖(x : E) - (y : E)‖ = 0 := by
    change r * ‖(x : E) - (y : E)‖ ≤ 0 at h
    have hnonneg := norm_nonneg ((x : E) - (y : E))
    nlinarith
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))

def graphShift (A : E →ₗ.[ℂ] E) (r : ℝ) : A.graph →L[ℂ] E :=
  ((ContinuousLinearMap.snd ℂ E E) +
    (r : ℂ) • ContinuousLinearMap.fst ℂ E E).comp A.graph.subtypeL

@[simp] theorem graphShift_apply (A : E →ₗ.[ℂ] E) (r : ℝ) (p : A.graph) :
    graphShift A r p = (p : E × E).2 + (r : ℂ) • (p : E × E).1 := rfl

theorem graphShift_norm_bound (A : E →ₗ.[ℂ] E)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (p : A.graph) :
    ‖p‖ ≤ (r⁻¹ + 1) * ‖graphShift A r p‖ := by
  rcases p with ⟨p, hp⟩
  obtain ⟨x, rfl⟩ := (A.mem_graph_iff').mp hp
  change max ‖(x : E)‖ ‖A x‖ ≤ (r⁻¹ + 1) * ‖shiftLinear A r x‖
  apply max_le
  · have h := norm_le_inv_shift A hpos r hr x
    nlinarith [norm_nonneg (shiftLinear A r x)]
  · have h := operator_norm_le_shift A hpos r hr.le x
    have hi : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
    nlinarith [mul_nonneg hi (norm_nonneg (shiftLinear A r x))]

theorem graphShift_antilipschitz (A : E →ₗ.[ℂ] E)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) :
    AntilipschitzWith ⟨r⁻¹ + 1, by positivity⟩ (graphShift A r) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  simpa only [dist_eq_norm, ← _root_.map_sub] using graphShift_norm_bound A hpos r hr (p - q)

theorem shift_surjective (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) : Function.Surjective (shiftLinear A r) := by
  letI : CompleteSpace A.graph :=
    IsClosed.completeSpace_coe (hs := hA.isClosed)
  let T : A.graph →L[ℂ] E := graphShift A r
  have hanti : AntilipschitzWith ⟨r⁻¹ + 1, by positivity⟩ T :=
    graphShift_antilipschitz A hpos r hr
  letI : CompleteSpace (LinearMap.range T) := hanti.completeSpace_range_clm
  have ho : (LinearMap.range T)ᗮ = ⊥ := by
    apply le_antisymm
    · intro y hy
      have hp : ∀ x : A.domain,
          inner ℂ (-((r : ℂ) • y)) (x : E) = inner ℂ y (A x) := by
        intro x
        have hz := ((LinearMap.range T).mem_orthogonal' y).mp hy
          (T ⟨((x : E), A x), A.mem_graph x⟩) ⟨_, rfl⟩
        change inner ℂ y (A x + (r : ℂ) • (x : E)) = 0 at hz
        rw [inner_add_right, inner_smul_right] at hz
        rw [inner_neg_left, inner_smul_left, Complex.conj_ofReal]
        exact (eq_neg_of_add_eq_zero_left hz).symm
      obtain ⟨hyA, hAy⟩ := selfAdjoint_value_of_pairing A hA y (-((r : ℂ) • y)) hp
      have hc := shift_coercive A hpos r hr ⟨y, hyA⟩
      rw [shiftLinear_apply, hAy, neg_add_cancel, norm_zero] at hc
      have hn : ‖y‖ = 0 := by
        have hnonneg := norm_nonneg y
        nlinarith
      exact (Submodule.mem_bot ℂ).mpr (norm_eq_zero.mp hn)
    · exact bot_le
  have ht : LinearMap.range T = ⊤ := Submodule.orthogonal_eq_bot_iff.mp ho
  have hs : Function.Surjective T := LinearMap.range_eq_top.mp ht
  intro y
  obtain ⟨p, hp⟩ := hs y
  obtain ⟨x, hx⟩ := (A.mem_graph_iff').mp p.property
  refine ⟨x, ?_⟩
  change (p : E × E).2 + (r : ℂ) • (p : E × E).1 = y at hp
  rw [← hx] at hp
  exact hp

def shiftEquiv (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) : A.domain ≃ₗ[ℂ] E :=
  LinearEquiv.ofBijective (shiftLinear A r)
    ⟨shift_injective A hpos r hr, shift_surjective A hA hpos r hr⟩

def inverseDomain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) : E →ₗ[ℂ] A.domain :=
  (shiftEquiv A hA hpos r hr).symm.toLinearMap

theorem shift_inverseDomain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (y : E) :
    shiftLinear A r (inverseDomain A hA hpos r hr y) = y :=
  (shiftEquiv A hA hpos r hr).apply_symm_apply y

theorem inverseDomain_shift (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (x : A.domain) :
    inverseDomain A hA hpos r hr (shiftLinear A r x) = x :=
  (shiftEquiv A hA hpos r hr).symm_apply_apply x

def resolventLinear (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) : E →ₗ[ℂ] E :=
  A.domain.subtype.comp (inverseDomain A hA hpos r hr)

theorem resolventLinear_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (y : E) :
    ‖resolventLinear A hA hpos r hr y‖ ≤ r⁻¹ * ‖y‖ := by
  have h := norm_le_inv_shift A hpos r hr (inverseDomain A hA hpos r hr y)
  rw [shift_inverseDomain] at h
  exact h

def resolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) : E →L[ℂ] E :=
  (resolventLinear A hA hpos r hr).mkContinuous r⁻¹
    (resolventLinear_bound A hA hpos r hr)

@[simp] theorem inverseDomain_coe (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (y : E) :
    (inverseDomain A hA hpos r hr y : E) = resolvent A hA hpos r hr y := rfl

theorem resolvent_mem_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (y : E) : resolvent A hA hpos r hr y ∈ A.domain :=
  (inverseDomain A hA hpos r hr y).property

theorem shift_resolvent_apply (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (y : E) :
    A (inverseDomain A hA hpos r hr y) +
      (r : ℂ) • resolvent A hA hpos r hr y = y :=
  shift_inverseDomain A hA hpos r hr y

theorem resolvent_shift_apply (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (x : A.domain) :
    resolvent A hA hpos r hr (A x + (r : ℂ) • (x : E)) = (x : E) :=
  congrArg (fun u : A.domain => (u : E)) (inverseDomain_shift A hA hpos r hr x)

theorem resolvent_norm_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (y : E) :
    ‖resolvent A hA hpos r hr y‖ ≤ r⁻¹ * ‖y‖ :=
  resolventLinear_bound A hA hpos r hr y

theorem resolvent_opNorm_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) : ‖resolvent A hA hpos r hr‖ ≤ r⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr.le)
    (resolvent_norm_bound A hA hpos r hr)

def normalizedResolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) : E →L[ℂ] E :=
  (r : ℂ) • resolvent A hA hpos r hr

@[simp] theorem normalizedResolvent_apply (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (y : E) :
    normalizedResolvent A hA hpos r hr y = (r : ℂ) • resolvent A hA hpos r hr y := rfl

theorem normalizedResolvent_norm_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (y : E) :
    ‖normalizedResolvent A hA hpos r hr y‖ ≤ ‖y‖ := by
  rw [normalizedResolvent_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  have h := mul_le_mul_of_nonneg_left (resolvent_norm_bound A hA hpos r hr y) hr.le
  simpa only [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul] using h

theorem normalizedResolvent_opNorm_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) : ‖normalizedResolvent A hA hpos r hr‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  simpa only [one_mul] using normalizedResolvent_norm_bound A hA hpos r hr y

theorem complement_norm_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r : ℝ) (hr : 0 < r) (y : E) :
    ‖y - normalizedResolvent A hA hpos r hr y‖ ≤ ‖y‖ := by
  have h := operator_norm_le_shift A hpos r hr.le (inverseDomain A hA hpos r hr y)
  rw [shift_inverseDomain] at h
  have ha := eq_sub_of_add_eq (shift_resolvent_apply A hA hpos r hr y)
  rw [ha] at h
  exact h

theorem resolvent_parameter_identity (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (y : E) :
    resolvent A hA hpos s hs y = resolvent A hA hpos r hr y +
      ((r - s : ℝ) : ℂ) • resolvent A hA hpos r hr (resolvent A hA hpos s hs y) := by
  let u := inverseDomain A hA hpos s hs y
  have hu : A u = y - (s : ℂ) • (u : E) :=
    eq_sub_of_add_eq (shift_resolvent_apply A hA hpos s hs y)
  calc
    resolvent A hA hpos s hs y =
        resolvent A hA hpos r hr (A u + (r : ℂ) • (u : E)) :=
      (resolvent_shift_apply A hA hpos r hr u).symm
    _ = resolvent A hA hpos r hr (y + ((r - s : ℝ) : ℂ) • (u : E)) := by
      congr 1
      rw [hu, Complex.ofReal_sub]
      module
    _ = _ := by rw [_root_.map_add, _root_.map_smul]; rfl

theorem normalizedResolvent_difference (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (y : E) :
    normalizedResolvent A hA hpos r hr y - normalizedResolvent A hA hpos s hs y =
      ((r - s : ℝ) : ℂ) • resolvent A hA hpos r hr
        (y - normalizedResolvent A hA hpos s hs y) := by
  simp only [normalizedResolvent_apply]
  calc
    (r : ℂ) • resolvent A hA hpos r hr y -
        (s : ℂ) • resolvent A hA hpos s hs y =
      (r : ℂ) • resolvent A hA hpos r hr y -
        (s : ℂ) • (resolvent A hA hpos r hr y +
          ((r - s : ℝ) : ℂ) • resolvent A hA hpos r hr (resolvent A hA hpos s hs y)) :=
      congrArg (fun v : E => (r : ℂ) • resolvent A hA hpos r hr y - (s : ℂ) • v)
        (resolvent_parameter_identity A hA hpos r s hr hs y)
    _ = _ := by
      rw [_root_.map_sub, _root_.map_smul, Complex.ofReal_sub]
      module

theorem normalizedResolvent_parameter_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hpos : ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ‖normalizedResolvent A hA hpos r hr - normalizedResolvent A hA hpos s hs‖ ≤
      |r - s| / min r s := by
  have hm : 0 < min r s := lt_min hr hs
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (abs_nonneg _) hm.le)
  intro y
  change ‖normalizedResolvent A hA hpos r hr y -
    normalizedResolvent A hA hpos s hs y‖ ≤ _
  rw [normalizedResolvent_difference, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  calc
    |r - s| * ‖resolvent A hA hpos r hr (y - normalizedResolvent A hA hpos s hs y)‖ ≤
        |r - s| * (r⁻¹ * ‖y - normalizedResolvent A hA hpos s hs y‖) :=
      mul_le_mul_of_nonneg_left (resolvent_norm_bound A hA hpos r hr _) (abs_nonneg _)
    _ ≤ |r - s| * (r⁻¹ * ‖y‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (complement_norm_bound A hA hpos s hs y)
          (inv_nonneg.mpr hr.le)) (abs_nonneg _)
    _ = (|r - s| / r) * ‖y‖ := by rw [div_eq_mul_inv, mul_assoc]
    _ ≤ (|r - s| / min r s) * ‖y‖ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_left r s)) (norm_nonneg _)

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveRealResolvent
