import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointResidualBound
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowPerturbation
open NativeSelfAdjointFlowGroup NativeSelfAdjointFlowGenerator
open NativeSelfAdjointFlowDomain NativePhotonCoupledOperator
open scoped Topology InnerProductSpace
set_option maxHeartbeats 2400000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem paired_derivative (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (x y : A.domain) (t s : ℝ) :
    HasDerivAt (fun r => inner ℂ (unitaryFlow A hA (r-t) (y : E))
      (unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) r (x : E)))
      (Complex.I * inner ℂ (unitaryFlow A hA (s-t) (y : E))
        (V (unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) s (x : E)))) s := by
  let C := boundedPerturb A V
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V hV
  have hu := (unitaryFlow_derivative A hA (s-t) y).scomp s
    ((hasDerivAt_id s).sub_const t)
  simp only [one_smul, Function.comp_def, id_eq] at hu
  have hv := unitaryFlow_derivative C hC s x
  have h := hu.inner ℂ hv
  rw [← unitaryFlow_generator_commute A hA (s-t) y,
    ← unitaryFlow_generator_commute C hC s x] at h
  have hc := RecognitionPhysics.Foundation.NativeSelfAdjointResolvent.symmetric A hA
    ⟨unitaryFlow A hA (s-t) (y : E), unitaryFlow_mem_domain A hA (s-t) y⟩
    ⟨unitaryFlow C hC s (x : E), unitaryFlow_mem_domain C hC s x⟩
  convert h using 1
  change Complex.I * inner ℂ _ (V _) = inner ℂ _ (Complex.I • (A _ + V _)) +
    inner ℂ (Complex.I • A _) _
  rw [inner_smul_right, inner_smul_left, Complex.conj_I, inner_add_right, hc]
  dsimp only [C, Submodule.subtype_apply]
  ring

theorem paired_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (x y : A.domain) (t : ℝ) :
    ‖inner ℂ (y : E)
      (unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) t (x : E) -
       unitaryFlow A hA t (x : E))‖ ≤ |t| * (‖(y : E)‖ * ‖V‖ * ‖(x : E)‖) := by
  let C := boundedPerturb A V
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V hV
  have hb (s : ℝ) :
      ‖Complex.I * inner ℂ (unitaryFlow A hA (s-t) (y : E))
        (V (unitaryFlow C hC s (x : E)))‖ ≤ ‖(y : E)‖ * ‖V‖ * ‖(x : E)‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc
      _ ≤ ‖unitaryFlow A hA (s-t) (y : E)‖ * ‖V (unitaryFlow C hC s (x : E))‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖(y : E)‖ * (‖V‖ * ‖(x : E)‖) := by
        rw [(unitaryFlow A hA (s-t)).norm_map]
        have hop := V.le_opNorm (unitaryFlow C hC s (x : E))
        rw [(unitaryFlow C hC s).norm_map] at hop
        exact mul_le_mul_of_nonneg_left hop (norm_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => (paired_derivative A hA V hV x y t s).hasDerivWithinAt)
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => hb s)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  have hi : inner ℂ (unitaryFlow A hA (-t) (y : E)) (x : E) =
      inner ℂ (y : E) (unitaryFlow A hA t (x : E)) := by
    have hh := (unitaryFlow A hA t).inner_map_map
      (unitaryFlow A hA (-t) (y : E)) (x : E)
    rw [← unitaryFlow_add, add_neg_cancel, unitaryFlow_zero] at hh
    exact hh.symm
  simpa only [sub_self, zero_sub, unitaryFlow_zero, hi, ← inner_sub_right,
    sub_zero, Real.norm_eq_abs, mul_comm] using he

theorem boundedPerturb_flow_bound_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (x : A.domain) (t : ℝ) :
    ‖unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) t (x : E) -
      unitaryFlow A hA t (x : E)‖ ≤ |t| * ‖V‖ * ‖(x : E)‖ := by
  let C := boundedPerturb A V
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V hV
  let z : A.domain := ⟨unitaryFlow C hC t (x : E) - unitaryFlow A hA t (x : E),
    A.domain.sub_mem (unitaryFlow_mem_domain C hC t x) (unitaryFlow_mem_domain A hA t x)⟩
  have h := paired_bound A hA V hV x z t
  change ‖inner ℂ (z : E) (z : E)‖ ≤ _ at h
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  by_cases hz : ‖(z : E)‖ = 0
  · change ‖(z : E)‖ ≤ _
    rw [hz]
    positivity
  · change ‖(z : E)‖ ≤ _
    have hp : 0 < ‖(z : E)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    nlinarith

theorem boundedPerturb_flow_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (x : E) (t : ℝ) :
    ‖unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) t x -
      unitaryFlow A hA t x‖ ≤ |t| * ‖V‖ * ‖x‖ := by
  have hc : IsClosed {x : E |
      ‖unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV) t x -
        unitaryFlow A hA t x‖ ≤ |t| * ‖V‖ * ‖x‖} :=
    isClosed_le (((unitaryFlow _ _ t).continuous.sub (unitaryFlow A hA t).continuous).norm)
      (continuous_const.mul continuous_norm)
  exact hc.closure_subset_iff.mpr
    (fun x hx => boundedPerturb_flow_bound_domain A hA V hV ⟨x,hx⟩ t)
    (hA.dense_domain x)

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowPerturbation
