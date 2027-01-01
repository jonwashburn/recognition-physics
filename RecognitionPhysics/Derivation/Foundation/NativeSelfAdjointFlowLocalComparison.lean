import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGenerator
import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowLocalComparison

open NativeSelfAdjointFlowGroup NativeSelfAdjointFlowGenerator
open NativeSelfAdjointFlowDomain NativePhotonCoupledOperator
open scoped Topology InnerProductSpace
set_option maxHeartbeats 2000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem paired_derivative (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V W : E →L[ℂ] E)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (hW : ∀ x y, inner ℂ (W x) y = inner ℂ x (W y))
    (x y : A.domain) (t s : ℝ) :
    HasDerivAt (fun r => inner ℂ
      (unitaryFlow (boundedPerturb A W) (boundedPerturb_isSelfAdjoint A hA W hW)
        (r-t) (y : E))
      (unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV)
        r (x : E)))
      (Complex.I * inner ℂ
        (unitaryFlow (boundedPerturb A W) (boundedPerturb_isSelfAdjoint A hA W hW)
          (s-t) (y : E))
        ((V-W) (unitaryFlow (boundedPerturb A V)
          (boundedPerturb_isSelfAdjoint A hA V hV) s (x : E)))) s := by
  let B := boundedPerturb A W
  let C := boundedPerturb A V
  have hB : IsSelfAdjoint B := boundedPerturb_isSelfAdjoint A hA W hW
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V hV
  have hu := (unitaryFlow_derivative B hB (s-t) y).scomp s
    ((hasDerivAt_id s).sub_const t)
  simp only [one_smul, Function.comp_def, id_eq] at hu
  have hv := unitaryFlow_derivative C hC s x
  have h := hu.inner ℂ hv
  rw [← unitaryFlow_generator_commute B hB (s-t) y,
    ← unitaryFlow_generator_commute C hC s x] at h
  have hc := RecognitionPhysics.Foundation.NativeSelfAdjointResolvent.symmetric A hA
    ⟨unitaryFlow B hB (s-t) (y : E), unitaryFlow_mem_domain B hB (s-t) y⟩
    ⟨unitaryFlow C hC s (x : E), unitaryFlow_mem_domain C hC s x⟩
  convert h using 1
  change Complex.I * inner ℂ _ ((V-W) _) =
    inner ℂ _ (Complex.I • (A _ + V _)) +
      inner ℂ (Complex.I • (A _ + W _)) _
  rw [ContinuousLinearMap.sub_apply, inner_sub_right,
    inner_smul_right, inner_smul_left, Complex.conj_I,
    inner_add_right, inner_add_left, hc, hW]
  dsimp only [B, C, Submodule.subtype_apply]
  ring

theorem paired_interval_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V W : E →L[ℂ] E)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (hW : ∀ x y, inner ℂ (W x) y = inner ℂ x (W y))
    (x y : A.domain) {t M : ℝ}
    (hM : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      ‖(V-W) (unitaryFlow (boundedPerturb A V)
        (boundedPerturb_isSelfAdjoint A hA V hV) s (x : E))‖ ≤ M) :
    ‖inner ℂ (y : E)
      (unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV)
        t (x : E) -
       unitaryFlow (boundedPerturb A W) (boundedPerturb_isSelfAdjoint A hA W hW)
        t (x : E))‖ ≤ |t| * (‖(y : E)‖ * M) := by
  let B := boundedPerturb A W
  let C := boundedPerturb A V
  have hB : IsSelfAdjoint B := boundedPerturb_isSelfAdjoint A hA W hW
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V hV
  have hb (s : ℝ) (hs : s ∈ Set.uIcc (0 : ℝ) t) :
      ‖Complex.I * inner ℂ (unitaryFlow B hB (s-t) (y : E))
        ((V-W) (unitaryFlow C hC s (x : E)))‖ ≤ ‖(y : E)‖ * M := by
    rw [norm_mul, Complex.norm_I, one_mul]
    apply (norm_inner_le_norm _ _).trans
    rw [(unitaryFlow B hB (s-t)).norm_map]
    exact mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg _)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ Set.uIcc (0 : ℝ) t) =>
      (paired_derivative A hA V W hV hW x y t s).hasDerivWithinAt)
    hb (convex_Icc (min (0 : ℝ) t) (max (0 : ℝ) t))
      Set.left_mem_uIcc Set.right_mem_uIcc
  have hi : inner ℂ (unitaryFlow B hB (-t) (y : E)) (x : E) =
      inner ℂ (y : E) (unitaryFlow B hB t (x : E)) := by
    have hh := (unitaryFlow B hB t).inner_map_map
      (unitaryFlow B hB (-t) (y : E)) (x : E)
    rw [← unitaryFlow_add, add_neg_cancel, unitaryFlow_zero] at hh
    exact hh.symm
  have he' : ‖inner ℂ (y : E) (unitaryFlow C hC t (x : E)) -
      inner ℂ (unitaryFlow B hB (-t) (y : E)) (x : E)‖ ≤
      |t| * (‖(y : E)‖ * M) := by
    simpa only [sub_self, zero_sub, unitaryFlow_zero,
      sub_zero, Real.norm_eq_abs, mul_comm] using he
  rw [hi, ← inner_sub_right] at he'
  exact he'

theorem flow_interval_bound_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V W : E →L[ℂ] E)
    (hV : ∀ x y, inner ℂ (V x) y = inner ℂ x (V y))
    (hW : ∀ x y, inner ℂ (W x) y = inner ℂ x (W y))
    (x : A.domain) {t M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      ‖(V-W) (unitaryFlow (boundedPerturb A V)
        (boundedPerturb_isSelfAdjoint A hA V hV) s (x : E))‖ ≤ M) :
    ‖unitaryFlow (boundedPerturb A V) (boundedPerturb_isSelfAdjoint A hA V hV)
        t (x : E) -
      unitaryFlow (boundedPerturb A W) (boundedPerturb_isSelfAdjoint A hA W hW)
        t (x : E)‖ ≤ |t| * M := by
  let B := boundedPerturb A W
  let C := boundedPerturb A V
  have hB : IsSelfAdjoint B := boundedPerturb_isSelfAdjoint A hA W hW
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V hV
  let z : A.domain := ⟨unitaryFlow C hC t (x : E) - unitaryFlow B hB t (x : E),
    A.domain.sub_mem (unitaryFlow_mem_domain C hC t x) (unitaryFlow_mem_domain B hB t x)⟩
  have h := paired_interval_bound A hA V W hV hW x z hM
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

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowLocalComparison
