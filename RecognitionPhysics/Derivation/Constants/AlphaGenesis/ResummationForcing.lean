import RecognitionPhysics.Derivation.Constants.AlphaGenesis.ResponseWeights
import RecognitionPhysics.Derivation.Constants.AlphaExponentialForm
import Mathlib
import RecognitionPhysics.Derivation.Constants
import RecognitionPhysics.Derivation.Constants.GapWeight
import RecognitionPhysics.Derivation.Constants.Alpha

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis

noncomputable section

structure DressingResponse where

  g : ℝ → ℝ

  factorizes : ∀ x y : ℝ, g (x + y) = g x * g y

  unit_response : HasDerivAt g (-1) 0

namespace DressingResponse

variable (R : DressingResponse)

theorem g_zero : R.g 0 = 1 := by
  have h : R.g 0 = R.g 0 * R.g 0 := by
    have h0 := R.factorizes 0 0
    simpa using h0
  have hz : R.g 0 * (R.g 0 - 1) = 0 := by
    rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.mp hz with h0 | h1
  · exfalso
    have hall : ∀ x, R.g x = 0 := by
      intro x
      have hx := R.factorizes x 0
      simpa [h0] using hx
    have hconst : R.g = fun _ => (0 : ℝ) := funext hall
    have hd : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (-1) 0 := by
      have hur := R.unit_response
      rw [hconst] at hur
      exact hur
    have hzero : ((-1 : ℝ)) = 0 := hd.unique (hasDerivAt_const 0 0)
    norm_num at hzero
  · linarith [sub_eq_zero.mp h1]

theorem hasDerivAt_neg_self (x : ℝ) : HasDerivAt R.g (-(R.g x)) x := by
  have hshift : HasDerivAt (fun y : ℝ => y - x) 1 x := (hasDerivAt_id x).sub_const x
  have hcomp0 : HasDerivAt (R.g ∘ fun y : ℝ => y - x) (-1 * 1) x := by
    apply HasDerivAt.comp
    · show HasDerivAt R.g (-1) ((fun y : ℝ => y - x) x)
      simpa [sub_self] using R.unit_response
    · exact hshift
  have hcomp : HasDerivAt (fun y : ℝ => R.g (y - x)) (-1 * 1) x := by
    simpa [Function.comp] using hcomp0
  have hmul : HasDerivAt (fun y : ℝ => R.g x * R.g (y - x)) (R.g x * (-1 * 1)) x :=
    hcomp.const_mul (R.g x)
  have hfun : (fun y : ℝ => R.g x * R.g (y - x)) = R.g := by
    funext y
    rw [← R.factorizes x (y - x)]
    congr 1
    ring
  rw [hfun] at hmul
  convert hmul using 1
  ring

theorem response_forced : ∀ ε : ℝ, R.g ε = Real.exp (-ε) := by

  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => R.g y * Real.exp y) 0 x := by
    intro x
    have hmul := (R.hasDerivAt_neg_self x).mul (Real.hasDerivAt_exp x)
    convert hmul using 1
    ring
  have hdiff : Differentiable ℝ (fun y : ℝ => R.g y * Real.exp y) :=
    fun x => (hd x).differentiableAt
  have hderiv : ∀ x : ℝ, deriv (fun y : ℝ => R.g y * Real.exp y) x = 0 :=
    fun x => (hd x).deriv
  have hconst : ∀ x : ℝ, R.g x * Real.exp x = R.g 0 * Real.exp 0 := by
    intro x
    exact is_const_of_deriv_eq_zero hdiff hderiv x 0
  intro ε
  have hε : R.g ε * Real.exp ε = 1 := by
    have hx := hconst ε
    simpa [R.g_zero] using hx
  have hexp : Real.exp ε ≠ 0 := (Real.exp_pos ε).ne'
  have hgε : R.g ε = (Real.exp ε)⁻¹ := by
    have h2 := congrArg (· * (Real.exp ε)⁻¹) hε
    simpa [mul_assoc, mul_inv_cancel₀ hexp] using h2
  rw [hgε, ← Real.exp_neg]

theorem no_additive_response : R.g ≠ fun ε => 1 - ε := by
  intro hcontra
  have h := R.factorizes 1 1
  rw [hcontra] at h
  norm_num at h

end DressingResponse

theorem additive_map_not_factorizing :
    ¬ (∀ x y : ℝ, (1 - (x + y)) = (1 - x) * (1 - y)) := by
  intro h
  have h11 := h 1 1
  norm_num at h11

def dressedCoupling (S δ : ℝ) : ℝ := S * Real.exp (-(δ / S))

theorem dressedCoupling_forced (R : DressingResponse) (S δ : ℝ) :
    S * R.g (δ / S) = dressedCoupling S δ := by
  rw [R.response_forced (δ / S)]
  rfl

theorem alphaInv_eq_seed_mul_forced_weight :
    Constants.alphaInv =
      Constants.alpha_seed *
        ResponseWeights.contWeight
          (Constants.w8_from_eight_tick / Constants.alpha_seed) := by
  rw [ResponseWeights.contWeight_gibbs]
  simp only [Constants.alphaInv]
  have hgap : Constants.f_gap = Constants.w8_from_eight_tick * Real.log Constants.phi := rfl
  rw [hgap]
  congr 1
  congr 1
  ring

theorem response_is_forced_measure (R : DressingResponse) (t : ℝ) :
    R.g (Real.log Constants.phi * t) = ResponseWeights.contWeight t := by
  rw [R.response_forced, ResponseWeights.contWeight_gibbs]
  congr 1
  ring

end

end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation

namespace RecognitionPhysics.Derivation.Constants.AlphaExponentialForm

theorem constant_log_derivative_uniqueness : exponential_form_from_constant_log_derivative := by
  intro g hg0 hp hd hder x
  let F : ℝ → ℝ := fun y => Real.log (g y) + y / alpha_seed
  have hdiff : Differentiable ℝ g := hd.differentiable (by simp)
  have hF (y : ℝ) : HasDerivAt F 0 y := by
    have hlog : HasDerivAt (fun z => Real.log (g z)) (-(1 / alpha_seed)) y := by
      rw [← hder y]
      exact ((hdiff y).log (hp y).ne').hasDerivAt
    simpa [F] using hlog.add ((hasDerivAt_id y).div_const alpha_seed)
  have hc := is_const_of_deriv_eq_zero (show Differentiable ℝ F from
    fun y => (hF y).differentiableAt) (fun y => (hF y).deriv) x 0
  have he : Real.log (g x) = Real.log alpha_seed + -(x / alpha_seed) := by
    simp [F, hg0] at hc
    unfold alpha_seed
    linarith
  rw [← Real.exp_log (hp x), he, Real.exp_add, Real.exp_log alpha_seed_positive]

end RecognitionPhysics.Derivation.Constants.AlphaExponentialForm
