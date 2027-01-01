import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import RecognitionPhysics.Derivation.Cost.CalibrationBoundary.NonnegativeDAlembert

namespace RecognitionPhysics.Derivation
namespace Cost
namespace CalibrationBoundary

noncomputable section

open Set
open scoped Topology

private theorem measurable_arcosh : Measurable Real.arcosh := by
  have hlog : Measurable Real.log :=
    measurable_of_continuousOn_compl_singleton (0 : ℝ) (by
      intro x hx
      exact (Real.continuousAt_log hx).continuousWithinAt)
  have harg :
      Measurable fun x : ℝ => x + Real.sqrt (x ^ 2 - 1) := by
    exact (continuous_id.add (Real.continuous_sqrt.comp
      ((continuous_id.pow 2).sub continuous_const))).measurable
  simpa [Real.arcosh] using hlog.comp harg

private theorem measurable_abs_of_measurable_cosh_addHom (a : ℝ →+ ℝ)
    (ha : Measurable fun t : ℝ => Real.cosh (a t)) :
    Measurable fun t : ℝ => |a t| := by
  have h :
      (fun t : ℝ => |a t|) =
        fun t : ℝ => Real.arcosh (Real.cosh (a t)) := by
    funext t
    rw [← Real.cosh_abs]
    exact (Real.arcosh_cosh (abs_nonneg (a t))).symm
  rw [h]
  exact measurable_arcosh.comp ha

theorem measurable_addHom_of_measurable_cosh (a : ℝ →+ ℝ)
    (ha : Measurable fun t : ℝ => Real.cosh (a t)) :
    Measurable a := by
  by_cases hzero : ∀ t : ℝ, a t = 0
  · exact measurable_const' fun x y => by simp [hzero x, hzero y]
  · push_neg at hzero
    rcases hzero with ⟨x₀, hx₀⟩
    let c : ℝ := a x₀
    have hc : c ≠ 0 := by simpa [c] using hx₀
    have habs : Measurable fun t : ℝ => |a t| :=
      measurable_abs_of_measurable_cosh_addHom a ha
    have hshift : Measurable fun t : ℝ => |a (t + x₀)| :=
      habs.comp (measurable_id.add measurable_const)
    have hformula :
        ∀ t : ℝ,
          a t =
            ((|a (t + x₀)| ^ 2 - |a t| ^ 2 - c ^ 2) / (2 * c)) := by
      intro t
      have hmap : a (t + x₀) = a t + c := by
        simp [c]
      have hs₁ : |a (t + x₀)| ^ 2 = a (t + x₀) ^ 2 := sq_abs _
      have hs₂ : |a t| ^ 2 = a t ^ 2 := sq_abs _
      calc
        a t = ((a t + c) ^ 2 - a t ^ 2 - c ^ 2) / (2 * c) := by
          field_simp [hc]
          ring
        _ = ((|a (t + x₀)| ^ 2 - |a t| ^ 2 - c ^ 2) / (2 * c)) := by
          rw [hs₁, hs₂, hmap]
    have hmeas :
        Measurable fun t : ℝ =>
          ((|a (t + x₀)| ^ 2 - |a t| ^ 2 - c ^ 2) / (2 * c)) := by
      exact (((hshift.pow measurable_const).sub (habs.pow measurable_const)).sub
        measurable_const).div measurable_const
    convert hmeas using 1
    funext t
    exact hformula t

private def additiveCoordinateToReal
    (a : AdditiveCoordinate (Multiplicative ℝ)) : ℝ →+ ℝ where
  toFun t := a (Additive.ofMul (Multiplicative.ofAdd t))
  map_zero' := by
    change a 0 = 0
    exact map_zero a
  map_add' t u := by
    change a (Additive.ofMul (Multiplicative.ofAdd (t + u))) =
      a (Additive.ofMul (Multiplicative.ofAdd t)) +
        a (Additive.ofMul (Multiplicative.ofAdd u))
    simp

theorem measurable_nonnegative_dAlembert_cosh_addHom
    (H : ℝ → ℝ) (hH : Measurable H)
    (hLower : ∀ t : ℝ, 1 ≤ H t) (hZero : H 0 = 1)
    (hDA : ∀ t u : ℝ, H (t + u) + H (t - u) = 2 * H t * H u) :
    ∃ a : ℝ →+ ℝ, Measurable a ∧ ∀ t : ℝ, H t = Real.cosh (a t) := by
  let K : Multiplicative ℝ → ℝ := fun x => H x.toAdd
  have hLowerK : ∀ x : Multiplicative ℝ, 1 ≤ K x := by
    intro x
    exact hLower x.toAdd
  have hOneK : K 1 = 1 := by
    simpa [K] using hZero
  have hDAK : DAlembert K := by
    intro x y
    simpa [K] using
      hDA x.toAdd y.toAdd
  rcases nonnegativeDAlembertClassifierTarget K hLowerK hOneK hDAK with ⟨b, hb⟩
  let a : ℝ →+ ℝ := additiveCoordinateToReal b
  have hHcosh : ∀ t : ℝ, H t = Real.cosh (a t) := by
    intro t
    have ht := hb (Multiplicative.ofAdd t)
    simpa [K, a, additiveCoordinateToReal, coshOfAdditive] using ht
  have hcosh_meas : Measurable fun t : ℝ => Real.cosh (a t) := by
    convert hH using 1
    funext t
    exact (hHcosh t).symm
  exact ⟨a, measurable_addHom_of_measurable_cosh a hcosh_meas, hHcosh⟩

theorem measurable_addHom_real_linear (a : ℝ →+ ℝ) (ha : Measurable a) :
    ∃ lam : ℝ, ∀ t : ℝ, a t = lam * t := by
  have hcont : Continuous a := MeasureTheory.Measure.AddMonoidHom.continuous_of_measurable a ha
  refine ⟨a 1, ?_⟩
  intro t
  let L := a.toRealLinearMap hcont
  have h := L.map_smul t (1 : ℝ)
  simpa [L, smul_eq_mul, mul_comm] using h

theorem measurable_nonnegative_dAlembert_cosh_linear
    (H : ℝ → ℝ) (hH : Measurable H)
    (hLower : ∀ t : ℝ, 1 ≤ H t) (hZero : H 0 = 1)
    (hDA : ∀ t u : ℝ, H (t + u) + H (t - u) = 2 * H t * H u) :
    ∃ lam : ℝ, ∀ t : ℝ, H t = Real.cosh (lam * t) := by
  rcases measurable_nonnegative_dAlembert_cosh_addHom H hH hLower hZero hDA with
    ⟨a, ha_meas, haH⟩
  rcases measurable_addHom_real_linear a ha_meas with ⟨lam, hlam⟩
  refine ⟨lam, ?_⟩
  intro t
  rw [haH t, hlam t]

end

end CalibrationBoundary
end Cost
end RecognitionPhysics.Derivation
