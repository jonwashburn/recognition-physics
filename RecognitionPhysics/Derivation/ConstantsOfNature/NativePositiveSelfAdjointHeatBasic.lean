import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowLimit
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeFullSourceEuclideanKernel

open Filter
open RecognitionPhysics.Derivation.Foundation
open RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open NativeSelfAdjointCommutation NativeSelfAdjointStrongApprox
open NativeSelfAdjointFlowLimit
open scoped Topology InnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local instance : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E

def PositiveOnDomain (A : E →ₗ.[ℂ] E) : Prop :=
  ∀ x : A.domain, 0 ≤ (inner ℂ (x : E) (A x)).re

theorem resolvent_positive (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (r : ℝ) (hr : r ≠ 0) (x : E) :
    0 ≤ (inner ℂ x (resolvent A hA r hr x)).re := by
  let u := inverseDomain A hA r hr x
  have hs : A u + (Complex.I * (r : ℂ)) • (u : E) = x :=
    shift_resolvent A hA r hr x
  change 0 ≤ (inner ℂ x (u : E)).re
  rw [← hs, inner_add_left, Complex.add_re]
  have hz : (inner ℂ ((Complex.I * (r : ℂ)) • (u : E)) (u : E)).re = 0 := by
    have hu : inner ℂ (u : E) (u : E) = ((‖(u : E)‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow] using
        (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u : E))
    rw [inner_smul_left, hu]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re,
      Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hz, add_zero]
  change 0 ≤ RCLike.re (inner ℂ (A u) (u : E))
  rw [inner_re_symm]
  exact hp u

theorem regularized_positive (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (hp : PositiveOnDomain A) (r : ℝ) (hr : r ≠ 0) (x : E) :
    0 ≤ (inner ℂ x (regularized A hA r hr x)).re := by
  rw [regularized_apply, inner_smul_right, inner_add_right]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re]
  exact mul_nonneg (by positivity)
    (add_nonneg (resolvent_positive A hA hp r hr x)
      (resolvent_positive A hA hp (-r) (neg_ne_zero.mpr hr) x))

def boundedHeat (B : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ℝ (t • (-B))

theorem boundedHeat_zero (B : E →L[ℂ] E) : boundedHeat B 0 = 1 := by
  simp [boundedHeat]

theorem boundedHeat_add (B : E →L[ℂ] E) (s t : ℝ) :
    boundedHeat B (s + t) = boundedHeat B s * boundedHeat B t := by
  unfold boundedHeat
  rw [add_smul]
  apply NormedSpace.exp_add_of_commute
  show (s • -B) * (t • -B) = (t • -B) * (s • -B)
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm s t]

theorem commute_boundedHeat (B C : E →L[ℂ] E) (hc : Commute B C) (t : ℝ) :
    Commute B (boundedHeat C t) :=
  (hc.neg_right.smul_right t).exp_right (𝕂 := ℝ)

theorem boundedHeat_derivative (B : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (boundedHeat B) (-B * boundedHeat B t) t :=
  hasDerivAt_exp_smul_const' (-B) t

theorem boundedHeat_orbit_derivative (B : E →L[ℂ] E) (t : ℝ) (x : E) :
    HasDerivAt (fun s => boundedHeat B s x) (-B (boundedHeat B t x)) t := by
  simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply] using
    (((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (boundedHeat_derivative B t))

theorem boundedHeat_generator_derivative (B : E →L[ℂ] E) (t : ℝ) (x : E) :
    HasDerivAt (fun s => boundedHeat B s x) (-boundedHeat B t (B x)) t := by
  have hc := congrArg (fun T : E →L[ℂ] E => T x)
    (commute_boundedHeat B B (Commute.refl _) t).eq
  simp only [ContinuousLinearMap.mul_apply] at hc
  have hd := boundedHeat_orbit_derivative B t x
  rw [hc] at hd
  exact hd

theorem boundedHeat_continuous (B : E →L[ℂ] E) (x : E) :
    Continuous (fun t => boundedHeat B t x) :=
  continuous_iff_continuousAt.2 fun t => (boundedHeat_orbit_derivative B t x).continuousAt

theorem boundedHeat_contraction (B : E →L[ℂ] E)
    (hp : ∀ x, 0 ≤ (inner ℂ x (B x)).re) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    ‖boundedHeat B t x‖ ≤ ‖x‖ := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hd (s : ℝ) : HasDerivAt (fun u => ‖boundedHeat B u x‖ ^ 2)
      (-2 * (inner ℂ (boundedHeat B s x) (B (boundedHeat B s x))).re) s := by
    have h := (boundedHeat_orbit_derivative B s x).norm_sq
    change HasDerivAt (fun u => ‖boundedHeat B u x‖ ^ 2)
      (2 * (inner ℂ (boundedHeat B s x) (-B (boundedHeat B s x))).re) s at h
    simpa only [inner_neg_right, Complex.neg_re, mul_neg, neg_mul] using h
  have ha := antitone_of_hasDerivAt_nonpos hd (fun s => by
    change -2 * (inner ℂ (boundedHeat B s x) (B (boundedHeat B s x))).re ≤ 0
    nlinarith [hp (boundedHeat B s x)])
  have h := ha ht
  simp only [boundedHeat_zero, ContinuousLinearMap.one_apply] at h
  nlinarith [norm_nonneg (boundedHeat B t x), norm_nonneg x]

theorem boundedHeat_dist_le (B : E →L[ℂ] E)
    (hp : ∀ x, 0 ≤ (inner ℂ x (B x)).re) (t : ℝ) (ht : 0 ≤ t) (x y : E) :
    dist (boundedHeat B t x) (boundedHeat B t y) ≤ dist x y := by
  simpa only [dist_eq_norm, ← map_sub] using boundedHeat_contraction B hp t ht (x - y)

theorem boundedHeat_comparison (B C : E →L[ℂ] E)
    (hpB : ∀ x, 0 ≤ (inner ℂ x (B x)).re)
    (hpC : ∀ x, 0 ≤ (inner ℂ x (C x)).re)
    (hc : Commute B C) (t : ℝ) (ht : 0 ≤ t) (x : E) :
    ‖boundedHeat B t x - boundedHeat C t x‖ ≤ t * ‖(B - C) x‖ := by
  let f := fun s : ℝ => boundedHeat B (t - s) (boundedHeat C s x)
  have hd (s : ℝ) : HasDerivAt f
      (boundedHeat B (t - s) (boundedHeat C s ((B - C) x))) s := by
    have hleft : HasDerivAt (fun u : ℝ => boundedHeat B (t - u))
        (B * boundedHeat B (t - s)) s := by
      simpa only [Function.comp_def, zero_sub, neg_one_smul, neg_mul,
        neg_neg, one_mul] using
        (boundedHeat_derivative B (t - s)).scomp s
          ((hasDerivAt_const s t).sub (hasDerivAt_id s))
    have hh := hleft.mul (boundedHeat_derivative C s)
    have hb := (commute_boundedHeat B B (Commute.refl _) (t - s)).eq
    have hbc := (commute_boundedHeat B C hc s).eq
    have hcc := (commute_boundedHeat C C (Commute.refl _) s).eq
    have he : (B * boundedHeat B (t - s)) * boundedHeat C s +
        boundedHeat B (t - s) * (-C * boundedHeat C s) =
        boundedHeat B (t - s) * boundedHeat C s * (B - C) := by
      calc
        _ = boundedHeat B (t - s) * (B * boundedHeat C s) -
            boundedHeat B (t - s) * (C * boundedHeat C s) := by
          rw [hb]
          noncomm_ring
        _ = boundedHeat B (t - s) * (boundedHeat C s * B) -
            boundedHeat B (t - s) * (boundedHeat C s * C) := by rw [hbc, hcc]
        _ = _ := by noncomm_ring
    rw [he] at hh
    simpa only [f, ContinuousLinearMap.mul_apply] using
      (((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hh)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ Set.Icc (0 : ℝ) t) => (hd s).hasDerivWithinAt)
    (fun s (hs : s ∈ Set.Icc (0 : ℝ) t) =>
      (boundedHeat_contraction B hpB (t - s) (sub_nonneg.mpr hs.2) _).trans
        (boundedHeat_contraction C hpC s hs.1 _))
    (convex_Icc (0 : ℝ) t) (show (0 : ℝ) ∈ Set.Icc 0 t from ⟨le_rfl, ht⟩)
    (show t ∈ Set.Icc (0 : ℝ) t from ⟨ht, le_rfl⟩)
  simpa only [f, sub_self, sub_zero, boundedHeat_zero, ContinuousLinearMap.one_apply,
    Real.norm_eq_abs, abs_of_nonneg ht, norm_sub_rev, mul_comm] using he

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeFullSourceEuclideanKernel
