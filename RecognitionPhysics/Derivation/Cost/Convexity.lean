import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import RecognitionPhysics.Derivation.Cost

namespace RecognitionPhysics.Derivation
namespace Cost

open Real Set

open scoped Real

theorem cosh_strictly_convex : StrictConvexOn ℝ univ Real.cosh := by
  apply strictConvexOn_of_deriv2_pos convex_univ
  ·
    exact Real.continuous_cosh.continuousOn
  ·
    intro x _

    show 0 < deriv^[2] Real.cosh x
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply]

    have h1 : deriv Real.cosh = Real.sinh := Real.deriv_cosh

    have h2 : deriv Real.sinh = Real.cosh := Real.deriv_sinh

    rw [h1, congrFun h2 x]
    exact Real.cosh_pos x

theorem strictConvexOn_cosh : StrictConvexOn ℝ univ Real.cosh := cosh_strictly_convex

lemma Jlog_eq_cosh_sub_one (t : ℝ) : Jlog t = Real.cosh t - 1 :=
  Jlog_as_cosh t

theorem Jlog_strictConvexOn : StrictConvexOn ℝ univ Jlog := by

  have h : Jlog = fun t => Real.cosh t - 1 := by ext t; exact Jlog_eq_cosh_sub_one t
  rw [h]
  exact strictConvexOn_cosh.add_const (-1)

noncomputable def JcostDeriv (x : ℝ) : ℝ := (1 - x ^ (-2 : ℤ)) / 2

lemma hasDerivAt_Jcost_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Jcost (JcostDeriv x) x := by

  unfold Jcost JcostDeriv
  have hne : x ≠ 0 := hx.ne'

  have h1 : HasDerivAt (fun y => y) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun y => y⁻¹) (-(x^2)⁻¹) x := by
    have hinv := hasDerivAt_inv hne
    simp only [neg_neg] at hinv
    convert hinv using 1
  have h3 : HasDerivAt (fun y => y + y⁻¹) (1 + (-(x^2)⁻¹)) x := h1.add h2
  have h4 : HasDerivAt (fun y => (y + y⁻¹) / 2) ((1 + (-(x^2)⁻¹)) / 2) x := h3.div_const 2
  have h5 : HasDerivAt (fun y => (y + y⁻¹) / 2 - 1) ((1 + (-(x^2)⁻¹)) / 2) x := h4.sub_const 1
  convert h5 using 1

lemma deriv_Jcost {x : ℝ} (hx : 0 < x) :
    deriv Jcost x = JcostDeriv x := (hasDerivAt_Jcost_pos hx).deriv

noncomputable def JcostDeriv' (x : ℝ) : ℝ := x ^ (-3 : ℤ)

lemma hasDerivAt_JcostDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt JcostDeriv (JcostDeriv' x) x := by

  unfold JcostDeriv JcostDeriv'
  have hne : x ≠ 0 := hx.ne'
  have h1 : HasDerivAt (fun y => (1 : ℝ)) 0 x := hasDerivAt_const x 1
  have h2 : HasDerivAt (fun y => y ^ (-2 : ℤ)) ((-2 : ℤ) * x ^ (-2 - 1 : ℤ)) x := by
    exact hasDerivAt_zpow (-2) x (Or.inl hne)
  have h3 : HasDerivAt (fun y => 1 - y ^ (-2 : ℤ)) (0 - (-2 : ℤ) * x ^ (-3 : ℤ)) x := h1.sub h2
  have h4 : HasDerivAt (fun y => (1 - y ^ (-2 : ℤ)) / 2) ((0 - (-2 : ℤ) * x ^ (-3 : ℤ)) / 2) x :=
    h3.div_const 2
  convert h4 using 1
  simp only [sub_neg_eq_add, zero_add, Int.cast_neg, Int.cast_ofNat]
  field_simp
  ring

lemma deriv_JcostDeriv {x : ℝ} (hx : 0 < x) :
    deriv JcostDeriv x = JcostDeriv' x := (hasDerivAt_JcostDeriv hx).deriv

lemma deriv2_Jcost {x : ℝ} (hx : 0 < x) :
    deriv (deriv Jcost) x = x ^ (-3 : ℤ) := by
  have h_event : ∀ᶠ y in nhds x, deriv Jcost y = JcostDeriv y := by
    have h_mem : Set.Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
    filter_upwards [h_mem] with y hy using deriv_Jcost hy
  have h_deriv2 : deriv (deriv Jcost) x = deriv JcostDeriv x :=
    Filter.EventuallyEq.deriv_eq h_event
  rw [h_deriv2, deriv_JcostDeriv hx]
  rfl

theorem deriv2_Jcost_one : deriv (deriv Jcost) 1 = 1 := by
  rw [deriv2_Jcost one_pos]
  simp

theorem Jcost_strictConvexOn_pos : StrictConvexOn ℝ (Ioi (0 : ℝ)) Jcost := by

  apply strictConvexOn_of_deriv2_pos (convex_Ioi 0)
  ·
    unfold Jcost
    apply ContinuousOn.sub
    · apply ContinuousOn.div_const
      apply ContinuousOn.add continuousOn_id
      exact continuousOn_inv₀.mono (fun x hx => ne_of_gt hx)
    · exact continuousOn_const
  ·
    intro x hx
    rw [interior_Ioi] at hx

    show 0 < deriv^[2] Jcost x
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply]

    have h_event : ∀ᶠ y in nhds x, deriv Jcost y = JcostDeriv y := by
      have h_mem : Ioi (0 : ℝ) ∈ nhds x := Ioi_mem_nhds hx
      filter_upwards [h_mem] with y hy using deriv_Jcost hy
    have h_deriv2 : deriv (deriv Jcost) x = deriv JcostDeriv x := Filter.EventuallyEq.deriv_eq h_event
    rw [h_deriv2, deriv_JcostDeriv hx]
    unfold JcostDeriv'

    have hx_pos : 0 < x := hx
    exact zpow_pos hx_pos (-3)

lemma Jcost_as_composition {x : ℝ} (hx : 0 < x) :
  Jcost x = Jlog (log x) := by

  unfold Jlog
  congr 1
  exact (Real.exp_log hx).symm

end Cost
end RecognitionPhysics.Derivation
