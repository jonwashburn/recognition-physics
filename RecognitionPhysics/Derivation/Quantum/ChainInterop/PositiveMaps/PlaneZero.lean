import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Complex Set

theorem periodic_phase_cos_obstruction (h : ℝ → ℝ) (hc : Continuous h)
    (hp : h (2 * Real.pi) = h 0) :
    ¬ ∀ t, 0 < Real.cos (h t - t) := by
  intro hpos
  have hpi := Real.pi_pos
  have hcont : Continuous (fun t => h t - t) := hc.sub continuous_id
  have hrange : h 0 - Real.pi ∈
      Set.Icc (h (2 * Real.pi) - 2 * Real.pi) (h 0 - 0) := by
    rw [hp]
    constructor <;> linarith
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hcont.continuousOn hrange
  have hz := hpos 0
  have htpos := hpos t
  dsimp only at he
  rw [he, Real.cos_sub_pi] at htpos
  simp only [sub_zero] at hz
  linarith

theorem continuous_nonzero_plane_phase (f : C(ℂ, ℂ)) (hne : ∀ z, f z ≠ 0) :
    ∃ g : C(ℂ, ℝ), ∀ z,
      f z = (‖f z‖ : ℂ) * Complex.exp ((g z : ℂ) * Complex.I) := by
  have hn : ∀ z, f z / (‖f z‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    intro z
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr (hne z))]
  let F : C(ℂ, Circle) :=
    { toFun := fun z => ⟨f z / (‖f z‖ : ℂ), hn z⟩
      continuous_toFun := Continuous.subtype_mk
        (f.continuous.div (Complex.continuous_ofReal.comp f.continuous.norm)
          (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne z)))) hn }
  obtain ⟨g, hg, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F
    (0 : ℂ) (Complex.arg (F 0)) (Circle.exp_arg (F 0))
  refine ⟨g, fun z => ?_⟩
  have he := congrArg (fun k : Circle => (k : ℂ)) (congr_fun hg.2 z)
  change Complex.exp ((g z : ℂ) * Complex.I) = f z / (‖f z‖ : ℂ) at he
  rw [he]
  exact (mul_div_cancel₀ (f z) (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (hne z)))).symm

theorem exists_zero_of_outward_circle (f : C(ℂ, ℂ)) (R : ℝ)
    (hout : ∀ t : ℝ, 0 < (star (Circle.exp t : ℂ) *
      f ((R : ℂ) * (Circle.exp t : ℂ))).re) :
    ∃ z, f z = 0 := by
  by_contra hzero
  have hne : ∀ z, f z ≠ 0 := by simpa only [not_exists] using hzero
  obtain ⟨g, hg⟩ := continuous_nonzero_plane_phase f hne
  let h : ℝ → ℝ := fun t => g ((R : ℂ) * (Circle.exp t : ℂ))
  have hc : Continuous h := g.continuous.comp
    (continuous_const.mul (continuous_subtype_val.comp Circle.exp.continuous))
  have hp : h (2 * Real.pi) = h 0 := by simp [h]
  apply periodic_phase_cos_obstruction h hc hp
  intro t
  have he : (star (Circle.exp t : ℂ) *
      f ((R : ℂ) * (Circle.exp t : ℂ))).re =
      ‖f ((R : ℂ) * (Circle.exp t : ℂ))‖ * Real.cos (h t - t) := by
    conv_lhs => rw [hg]
    simp only [Circle.coe_exp, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    dsimp [h]
    rw [Real.cos_sub]
    ring
  have hmul : 0 < ‖f ((R : ℂ) * (Circle.exp t : ℂ))‖ * Real.cos (h t - t) :=
    he ▸ hout t
  exact (mul_pos_iff_of_pos_left (norm_pos_iff.mpr (hne _))).mp hmul

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
