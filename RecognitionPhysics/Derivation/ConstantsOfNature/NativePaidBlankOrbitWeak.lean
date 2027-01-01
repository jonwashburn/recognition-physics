import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativePaidBlankOrbit
open Filter
open scoped Topology InnerProductSpace

theorem continuous_inner_zero_derivative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f q : ℝ → E) (q' : E) (hf : ContinuousAt f 0)
    (hq : HasDerivAt q q' 0) (hq0 : q 0 = 0) :
    HasDerivAt (fun t => inner ℂ (f t) (q t)) (inner ℂ (f 0) q') 0 := by
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  have h := (hf.tendsto.mono_left nhdsWithin_le_nhds).inner (𝕜 := ℂ) hq.tendsto_slope_zero
  simpa only [zero_add, hq0, inner_zero_right, sub_zero,
    inner_smul_right_eq_smul] using h

theorem weak_source_inner_derivative
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →ₗ.[ℂ] E) (hA : A.IsFormalAdjoint A)
    (J : E →L[ℂ] E) (p : ℝ → A.domain) (v : E)
    (hp : HasDerivAt (fun t => (p t : E)) v 0)
    (hAp : ContinuousAt (fun t => A (p t)) 0)
    (y : A.domain) (hy : (y : E) = J (p 0 : E)) :
    HasDerivAt (fun t => inner ℂ (A (p t)) (J (p t : E)))
      (inner ℂ v (A y) + inner ℂ (A (p 0)) (J v)) 0 := by
  let q : ℝ → E := fun t => J ((p t : E) - (p 0 : E))
  have hq : HasDerivAt q (J v) 0 := by
    simpa only [q] using (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (hp.sub_const (p 0 : E))
  have hr := continuous_inner_zero_derivative (fun t => A (p t)) q (J v)
    hAp hq (by simp only [q, sub_self, map_zero])
  have hl := hp.inner ℂ (hasDerivAt_const 0 (A y))
  have he : (fun t => inner ℂ (A (p t)) (J (p t : E))) =
      fun t => inner ℂ (p t : E) (A y) + inner ℂ (A (p t)) (q t) := by
    funext t
    have hs := hA (p t) y
    rw [hy] at hs
    simp only [q, map_sub, inner_sub_right, hs]
    ring
  rw [he]
  simpa only [inner_zero_right, zero_add] using hl.add hr

theorem blank_tangent_scalar
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : E →L[ℂ] E) (x ax ay : E) (c r : ℝ)
    (h1 : inner ℂ ax ay = 0) (h2 : inner ℂ x ay = 0)
    (h3 : inner ℂ ax (J ax) = 0) (h4 : inner ℂ ax (J x) = 0)
    (hJJ : J (J x) = x) :
    let v := (c : ℂ) • (Complex.I • (ax + (2*r : ℂ) • x - (r : ℂ) • J x))
    (inner ℂ v ay + inner ℂ ax (J v)).im =
      c*r*((inner ℂ (J x) ay).re - (inner ℂ x ax).re) := by
  dsimp only
  simp only [map_smul, map_sub, map_add, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    hJJ, h1, h2, h3, h4, mul_zero, zero_add, add_zero, zero_sub,
    Complex.conj_I, Complex.conj_ofReal, Complex.add_im, Complex.mul_im,
    Complex.mul_re, Complex.neg_im, Complex.neg_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [show (inner ℂ ax x).re = (inner ℂ x ax).re from inner_re_symm (𝕜 := ℂ) ax x]
  ring

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativePaidBlankOrbit
