import Mathlib
import RecognitionPhysics.Derivation.Foundation.PostingSpread.OneCellWalk

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.PostingSpread

noncomputable def tiltGen (κ F : ℝ) (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => hopGen κ ψ n + (F : ℂ) * (n : ℂ) * ψ n

noncomputable def tiltChange (κ F ħ : ℝ) (A : (ℤ → ℂ) → ℤ → ℂ) (ψ : ℤ → ℂ) : ℤ → ℂ :=
  fun n => Complex.I / (ħ : ℂ) * (tiltGen κ F (A ψ) n - A (tiltGen κ F ψ) n)

def fwdOp (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => ψ (n - 1)

def backOp (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => ψ (n + 1)

def fwd2Op (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => ψ (n - 2)

def back2Op (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => ψ (n + 2)

def idOp (ψ : ℤ → ℂ) : ℤ → ℂ := ψ

def crossFwdOp (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => (2 * (n : ℂ) - 1) * ψ (n - 1)

def crossBackOp (ψ : ℤ → ℂ) : ℤ → ℂ := fun n => (2 * (n : ℂ) + 1) * ψ (n + 1)

theorem tiltIdx1 (m : ℤ) : m - 1 - 1 = m - 2 := by ring
theorem tiltIdx2 (m : ℤ) : m + 1 + 1 = m + 2 := by ring
theorem tiltIdx3 (m : ℤ) : m - 1 + 2 = m + 1 := by ring
theorem tiltIdx4 (m : ℤ) : m + 2 - 1 = m + 1 := by ring
theorem tiltIdx5 (m : ℤ) : m + 1 + 2 = m + 3 := by ring
theorem tiltIdx6 (m : ℤ) : m + 2 + 1 = m + 3 := by ring
theorem tiltIdx7 (m : ℤ) : m - 2 - 1 = m - 3 := by ring
theorem tiltIdx8 (m : ℤ) : m - 1 - 2 = m - 3 := by ring
theorem tiltIdx9 (m : ℤ) : m - 2 + 1 = m - 1 := by ring
theorem tiltIdx10 (m : ℤ) : m + 1 - 2 = m - 1 := by ring

theorem tilt_fwd (κ F ħ : ℝ) :
    tiltChange κ F ħ fwdOp = fun ψ n => Complex.I * F / ħ * fwdOp ψ n := by
  funext ψ n
  simp only [tiltChange, tiltGen, hopGen, fwdOp, tiltIdx1, sub_add_cancel, add_sub_cancel_right]
  push_cast
  ring

theorem tilt_back (κ F ħ : ℝ) :
    tiltChange κ F ħ backOp = fun ψ n => -(Complex.I * F / ħ) * backOp ψ n := by
  funext ψ n
  simp only [tiltChange, tiltGen, hopGen, backOp, tiltIdx2, sub_add_cancel, add_sub_cancel_right]
  push_cast
  ring

theorem tilt_fwd2 (κ F ħ : ℝ) :
    tiltChange κ F ħ fwd2Op = fun ψ n => 2 * (Complex.I * F / ħ) * fwd2Op ψ n := by
  funext ψ n
  simp only [tiltChange, tiltGen, hopGen, fwd2Op, tiltIdx7, tiltIdx8, tiltIdx9, tiltIdx10]
  push_cast
  ring

theorem tilt_back2 (κ F ħ : ℝ) :
    tiltChange κ F ħ back2Op = fun ψ n => -(2 * (Complex.I * F / ħ)) * back2Op ψ n := by
  funext ψ n
  simp only [tiltChange, tiltGen, hopGen, back2Op, tiltIdx3, tiltIdx4, tiltIdx5, tiltIdx6]
  push_cast
  ring

theorem tilt_id (κ F ħ : ℝ) : tiltChange κ F ħ idOp = fun _ _ => 0 := by
  funext ψ n
  simp [tiltChange, idOp]

theorem tilt_place (κ F ħ : ℝ) :
    tiltChange κ F ħ placeOp = fun ψ n => Complex.I * κ / ħ * fwdOp ψ n + -(Complex.I * κ / ħ) * backOp ψ n := by
  funext ψ n
  simp only [tiltChange, tiltGen, hopGen, placeOp, fwdOp, backOp]
  push_cast
  ring

theorem tilt_placeSq (κ F ħ : ℝ) :
    tiltChange κ F ħ placeSqOp =
      fun ψ n => Complex.I * κ / ħ * crossFwdOp ψ n + -(Complex.I * κ / ħ) * crossBackOp ψ n := by
  funext ψ n
  simp only [tiltChange, tiltGen, hopGen, placeSqOp, placeOp, crossFwdOp, crossBackOp]
  push_cast
  ring

theorem tilt_crossFwd (κ F ħ : ℝ) :
    tiltChange κ F ħ crossFwdOp = fun ψ n => Complex.I * F / ħ * crossFwdOp ψ n +
      (2 * Complex.I * κ / ħ * fwd2Op ψ n + -(2 * Complex.I * κ / ħ) * idOp ψ n) := by
  funext ψ n
  simp only [tiltChange, tiltGen, hopGen, crossFwdOp, fwd2Op, idOp, tiltIdx1, sub_add_cancel, add_sub_cancel_right]
  push_cast
  ring

theorem tilt_crossBack (κ F ħ : ℝ) :
    tiltChange κ F ħ crossBackOp = fun ψ n => -(Complex.I * F / ħ) * crossBackOp ψ n +
      (-(2 * Complex.I * κ / ħ) * back2Op ψ n + 2 * Complex.I * κ / ħ * idOp ψ n) := by
  funext ψ n
  simp only [tiltChange, tiltGen, hopGen, crossBackOp, back2Op, idOp, tiltIdx2, sub_add_cancel, add_sub_cancel_right]
  push_cast
  ring

def EvolvesByTilt (κ F ħ : ℝ) (ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ) : Prop :=
  ∀ (A : (ℤ → ℂ) → ℤ → ℂ) (t : ℝ), HasDerivAt (fun s => ev s A) (ev t (tiltChange κ F ħ A)) t

def MeanLinear (ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ) : Prop :=
  ∀ (t : ℝ) (A B : (ℤ → ℂ) → ℤ → ℂ) (c : ℂ), ev t (fun ψ n => c * A ψ n + B ψ n) = c * ev t A + ev t B

section Means

variable {ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ}

theorem mean_zero_of_linear (hL : MeanLinear ev) (t : ℝ) : ev t (fun _ _ => 0) = 0 := by
  have h := hL t (fun _ _ => 0) (fun _ _ => 0) 1
  simp only [one_mul, mul_zero, add_zero] at h
  linear_combination -h

theorem mean_smul (hL : MeanLinear ev) (t : ℝ) (A : (ℤ → ℂ) → ℤ → ℂ) (c : ℂ) :
    ev t (fun ψ n => c * A ψ n) = c * ev t A := by
  have h := hL t A (fun _ _ => 0) c
  simp only [add_zero] at h
  rw [h, mean_zero_of_linear hL, add_zero]

theorem mean_two (hL : MeanLinear ev) (t : ℝ) (A B : (ℤ → ℂ) → ℤ → ℂ) (c d : ℂ) :
    ev t (fun ψ n => c * A ψ n + d * B ψ n) = c * ev t A + d * ev t B := by
  have h := hL t A (fun ψ n => d * B ψ n) c
  rw [mean_smul hL] at h
  exact h

theorem mean_three (hL : MeanLinear ev) (t : ℝ) (A B C : (ℤ → ℂ) → ℤ → ℂ) (a b d : ℂ) :
    ev t (fun ψ n => a * A ψ n + (b * B ψ n + d * C ψ n)) = a * ev t A + b * ev t B + d * ev t C := by
  have h := hL t A (fun ψ n => b * B ψ n + d * C ψ n) a
  rw [mean_two hL] at h
  exact h.trans (by ring)

end Means

theorem exp_ode {f : ℝ → ℂ} {a : ℂ} (h : ∀ t : ℝ, HasDerivAt f (a * f t) t) (t : ℝ) :
    f t = f 0 * Complex.exp (a * t) := by
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (-(a * s)) * f s) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => -(a * (s : ℂ))) (-(a * 1)) s :=
      ((hasDerivAt_id s).ofReal_comp.const_mul a).neg
    have := h1.cexp.mul (h s)
    convert this using 1
    ring
  have hc := const_of_deriv_zero hg t
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at hc
  have he : Complex.exp (a * t) * Complex.exp (-(a * t)) = 1 := by rw [← Complex.exp_add]; simp
  calc f t = Complex.exp (a * t) * (Complex.exp (-(a * t)) * f t) := by rw [← mul_assoc, he, one_mul]
    _ = f 0 * Complex.exp (a * t) := by rw [hc]; ring

theorem lin_ode {f : ℝ → ℂ} {a b : ℂ} (ha : a ≠ 0) (h : ∀ t : ℝ, HasDerivAt f (a * f t + b) t) (t : ℝ) :
    f t = (f 0 + b / a) * Complex.exp (a * t) - b / a := by
  have hg : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f s + b / a) (a * (f s + b / a)) s := by
    intro s
    have := (h s).add_const (b / a)
    convert this using 1
    field_simp
  have := exp_ode hg t
  simp only at this
  linear_combination this

theorem hasDerivAt_cexp_mul (a : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (a * s)) (a * Complex.exp (a * s)) s := by
  have h1 : HasDerivAt (fun s : ℝ => a * (s : ℂ)) (a * 1) s := (hasDerivAt_id s).ofReal_comp.const_mul a
  have := h1.cexp
  convert this using 1
  ring

section Run

variable {κ F ħ : ℝ} {ev : ℝ → ((ℤ → ℂ) → ℤ → ℂ) → ℂ}

theorem tilt_count (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) (t : ℝ) : ev t idOp = ev 0 idOp := by
  refine const_of_deriv_zero (f := fun s => ev s idOp) (fun s => ?_) t
  have := hE idOp s
  rwa [tilt_id, mean_zero_of_linear hL] at this

theorem tilt_fwd_run (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) (t : ℝ) :
    ev t fwdOp = ev 0 fwdOp * Complex.exp (Complex.I * F / ħ * t) := by
  refine exp_ode (f := fun s => ev s fwdOp) (fun s => ?_) t
  have := hE fwdOp s
  rwa [tilt_fwd, mean_smul hL] at this

theorem tilt_back_run (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) (t : ℝ) :
    ev t backOp = ev 0 backOp * Complex.exp (-(Complex.I * F / ħ) * t) := by
  refine exp_ode (f := fun s => ev s backOp) (fun s => ?_) t
  have := hE backOp s
  rwa [tilt_back, mean_smul hL] at this

theorem tilt_fwd2_run (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) (t : ℝ) :
    ev t fwd2Op = ev 0 fwd2Op * Complex.exp (2 * (Complex.I * F / ħ) * t) := by
  refine exp_ode (f := fun s => ev s fwd2Op) (fun s => ?_) t
  have := hE fwd2Op s
  rwa [tilt_fwd2, mean_smul hL] at this

theorem tilt_back2_run (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) (t : ℝ) :
    ev t back2Op = ev 0 back2Op * Complex.exp (-(2 * (Complex.I * F / ħ)) * t) := by
  refine exp_ode (f := fun s => ev s back2Op) (fun s => ?_) t
  have := hE back2Op s
  rwa [tilt_back2, mean_smul hL] at this

theorem tilt_mean_place (hħ : ħ ≠ 0) (hF : F ≠ 0) (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) (t : ℝ) :
    ev t placeOp = ev 0 placeOp + κ / F * (ev 0 fwdOp * (Complex.exp (Complex.I * F / ħ * t) - 1) +
      ev 0 backOp * (Complex.exp (-(Complex.I * F / ħ) * t) - 1)) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hF' : (F : ℂ) ≠ 0 := by exact_mod_cast hF
  set a : ℂ := Complex.I * F / ħ with ha
  let C : ℝ → ℂ := fun s => κ / F * (ev 0 fwdOp * (Complex.exp (a * s) - 1) + ev 0 backOp * (Complex.exp (-a * s) - 1))
  have hg : ∀ s : ℝ, HasDerivAt (fun s => ev s placeOp - C s) 0 s := by
    intro s
    have h1 := hE placeOp s
    rw [tilt_place, mean_two hL, tilt_fwd_run hE hL, tilt_back_run hE hL] at h1
    have h2 : HasDerivAt C (κ / F * (ev 0 fwdOp * (a * Complex.exp (a * s)) +
        ev 0 backOp * (-a * Complex.exp (-a * s)))) s :=
      ((((hasDerivAt_cexp_mul a s).sub_const 1).const_mul (ev 0 fwdOp)).add
        (((hasDerivAt_cexp_mul (-a) s).sub_const 1).const_mul (ev 0 backOp))).const_mul _
    convert h1.sub h2 using 1
    rw [ha]
    field_simp
    ring
  have hc := const_of_deriv_zero hg t
  have hC0 : C 0 = 0 := by simp [C]
  simp only [hC0, sub_zero] at hc
  have : ev t placeOp = ev 0 placeOp + C t := by linear_combination hc
  rw [this]

theorem bloch_return (hħ : ħ ≠ 0) (hF : F ≠ 0) (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) :
    ev (2 * Real.pi * ħ / F) placeOp = ev 0 placeOp := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hF' : (F : ℂ) ≠ 0 := by exact_mod_cast hF
  rw [tilt_mean_place hħ hF hE hL]
  have e1 : Complex.I * F / ħ * ((2 * Real.pi * ħ / F : ℝ) : ℂ) = 2 * Real.pi * Complex.I := by
    push_cast; field_simp
  have e2 : -(Complex.I * F / ħ) * ((2 * Real.pi * ħ / F : ℝ) : ℂ) = -(2 * Real.pi * Complex.I) := by
    rw [neg_mul, e1]
  rw [e1, e2, Complex.exp_two_pi_mul_I, Complex.exp_neg, Complex.exp_two_pi_mul_I]
  simp

theorem one_cell_crossFwd (hħ : ħ ≠ 0) (hF : F ≠ 0) (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) {c : ℤ}
    (hs : StartsOnOneCell ev c) (t : ℝ) :
    ev t crossFwdOp = 2 * κ / F * (1 - Complex.exp (Complex.I * F / ħ * t)) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hF' : (F : ℂ) ≠ 0 := by exact_mod_cast hF
  have ha : Complex.I * F / ħ ≠ 0 := by simp [hħ', hF', Complex.I_ne_zero]
  have hne1 : c - 1 ≠ c := by omega
  have hne2 : c - 2 ≠ c := by omega
  have h20 : ev 0 fwd2Op = 0 := by rw [hs]; simp [fwd2Op, oneCellChain, hne2]
  have hid : ∀ s, ev s idOp = 1 := fun s => by rw [tilt_count hE hL, hs]; simp [idOp, oneCellChain]
  have hode : ∀ s : ℝ, HasDerivAt (fun s => ev s crossFwdOp)
      (Complex.I * F / ħ * ev s crossFwdOp + -(2 * Complex.I * κ / ħ)) s := by
    intro s
    have h1 := hE crossFwdOp s
    rw [tilt_crossFwd, mean_three hL, tilt_fwd2_run hE hL, h20, hid] at h1
    convert h1 using 1
    ring
  have h := lin_ode ha hode t
  have hp0 : ev 0 crossFwdOp = 0 := by rw [hs]; simp [crossFwdOp, oneCellChain, hne1]
  rw [h, hp0]
  field_simp
  ring

theorem one_cell_crossBack (hħ : ħ ≠ 0) (hF : F ≠ 0) (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) {c : ℤ}
    (hs : StartsOnOneCell ev c) (t : ℝ) :
    ev t crossBackOp = 2 * κ / F * (1 - Complex.exp (-(Complex.I * F / ħ) * t)) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hF' : (F : ℂ) ≠ 0 := by exact_mod_cast hF
  have ha : -(Complex.I * F / ħ) ≠ 0 := by simp [hħ', hF', Complex.I_ne_zero]
  have hne1 : c + 1 ≠ c := by omega
  have hne2 : c + 2 ≠ c := by omega
  have h20 : ev 0 back2Op = 0 := by rw [hs]; simp [back2Op, oneCellChain, hne2]
  have hid : ∀ s, ev s idOp = 1 := fun s => by rw [tilt_count hE hL, hs]; simp [idOp, oneCellChain]
  have hode : ∀ s : ℝ, HasDerivAt (fun s => ev s crossBackOp)
      (-(Complex.I * F / ħ) * ev s crossBackOp + 2 * Complex.I * κ / ħ) s := by
    intro s
    have h1 := hE crossBackOp s
    rw [tilt_crossBack, mean_three hL, tilt_back2_run hE hL, h20, hid] at h1
    convert h1 using 1
    ring
  have h := lin_ode ha hode t
  have hq0 : ev 0 crossBackOp = 0 := by rw [hs]; simp [crossBackOp, oneCellChain, hne1]
  rw [h, hq0]
  field_simp
  ring

theorem one_cell_tilt_var (hħ : ħ ≠ 0) (hF : F ≠ 0) (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev) {c : ℤ}
    (hs : StartsOnOneCell ev c) (t : ℝ) :
    ev t placeSqOp - ev t placeOp ^ 2 =
      2 * κ ^ 2 / F ^ 2 * (2 - Complex.exp (Complex.I * F / ħ * t) - Complex.exp (-(Complex.I * F / ħ) * t)) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hF' : (F : ℂ) ≠ 0 := by exact_mod_cast hF
  have hne1 : c - 1 ≠ c := by omega
  have hne2 : c + 1 ≠ c := by omega
  set a : ℂ := Complex.I * F / ħ with ha

  have hx : ev t placeOp = c := by
    rw [tilt_mean_place hħ hF hE hL, hs, hs, hs]
    simp [placeOp, fwdOp, backOp, oneCellChain, hne1, hne2]

  let C : ℝ → ℂ := fun s => 2 * κ ^ 2 / F ^ 2 * (2 - Complex.exp (a * s) - Complex.exp (-a * s))
  have hg : ∀ s : ℝ, HasDerivAt (fun s => ev s placeSqOp - C s) 0 s := by
    intro s
    have h1 := hE placeSqOp s
    rw [tilt_placeSq, mean_two hL, one_cell_crossFwd hħ hF hE hL hs,
      one_cell_crossBack hħ hF hE hL hs] at h1
    have h2 : HasDerivAt C (2 * κ ^ 2 / F ^ 2 * (0 - a * Complex.exp (a * s) - -a * Complex.exp (-a * s))) s :=
      (((hasDerivAt_const s (2 : ℂ)).sub (hasDerivAt_cexp_mul a s)).sub (hasDerivAt_cexp_mul (-a) s)).const_mul _
    convert h1.sub h2 using 1
    rw [ha]
    field_simp
    ring
  have hc := const_of_deriv_zero hg t
  have hC0 : C 0 = 0 := by
    simp only [C, Complex.ofReal_zero, mul_zero, neg_mul, neg_zero, Complex.exp_zero]
    ring
  have hX0 : ev 0 placeSqOp = (c : ℂ) ^ 2 := by rw [hs]; simp [placeSqOp, placeOp, oneCellChain]; ring
  simp only [hC0, sub_zero, hX0] at hc
  rw [hx]
  have : ev t placeSqOp = (c : ℂ) ^ 2 + C t := by linear_combination hc
  rw [this]
  ring

theorem two_sub_exp_sub_exp (θ : ℝ) :
    2 - Complex.exp (θ * Complex.I) - Complex.exp (-(θ * Complex.I)) = ((4 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  have h1 := Complex.exp_mul_I (θ : ℂ)
  have h2 := Complex.exp_mul_I (-(θ : ℂ))
  rw [Complex.cos_neg, Complex.sin_neg, neg_mul] at h2
  rw [h1, h2]
  have hc : Complex.cos (θ : ℂ) = Complex.cos (2 * ((θ / 2 : ℝ) : ℂ)) := by push_cast; ring_nf
  rw [hc, Complex.cos_two_mul]
  have hs := Complex.sin_sq_add_cos_sq ((θ / 2 : ℝ) : ℂ)
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sin, Complex.ofReal_ofNat]
  linear_combination (-4) * hs

theorem one_cell_tilt_breathes (hħ : ħ ≠ 0) (hF : F ≠ 0) (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev)
    {c : ℤ} (hs : StartsOnOneCell ev c) (t : ℝ) :
    ev t placeSqOp - ev t placeOp ^ 2 = ((8 * κ ^ 2 / F ^ 2 * Real.sin (F * t / (2 * ħ)) ^ 2 : ℝ) : ℂ) := by
  rw [one_cell_tilt_var hħ hF hE hL hs t]
  have e : Complex.I * F / ħ * (t : ℂ) = ((F * t / ħ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have e' : -(Complex.I * F / ħ) * (t : ℂ) = -(((F * t / ħ : ℝ) : ℂ) * Complex.I) := by rw [neg_mul, e]
  rw [e, e', two_sub_exp_sub_exp]
  have : F * t / ħ / 2 = F * t / (2 * ħ) := by ring
  rw [this]
  push_cast
  ring

theorem one_cell_refocuses (hħ : ħ ≠ 0) (hF : F ≠ 0) (hE : EvolvesByTilt κ F ħ ev) (hL : MeanLinear ev)
    {c : ℤ} (hs : StartsOnOneCell ev c) :
    ev (2 * Real.pi * ħ / F) placeSqOp - ev (2 * Real.pi * ħ / F) placeOp ^ 2 = 0 := by
  rw [one_cell_tilt_breathes hħ hF hE hL hs]
  have : F * (2 * Real.pi * ħ / F) / (2 * ħ) = Real.pi := by field_simp
  rw [this, Real.sin_pi]
  simp

end Run

end RecognitionPhysics.Derivation.Foundation.PostingSpread
