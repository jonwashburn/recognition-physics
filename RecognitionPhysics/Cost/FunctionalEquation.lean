import Mathlib
import RecognitionPhysics.Cost.Jcost
import RecognitionPhysics.Cost.DAlembert

/-!
# The composition law and log curvature

For a cost `F` on the positive reals, write `G F t = F (exp t)` and
`H F t = G F t + 1`. Two conditions on `F` are studied here.

* `SatisfiesCompositionLaw F`: for all `x, y > 0`,
  `F (x * y) + F (x / y) = 2 * F x * F y + 2 * F x + 2 * F y`.
  In log coordinates this says exactly that `H F` solves the d'Alembert
  equation (`composition_law_equiv_coshAdd`).
* `HasLogCurvature (H F) 1`: the quotient `2 * F (exp t) / t²` tends to `1` as
  `t → 0` with `t ≠ 0`. This fixes the scale of `F` near the balance point
  `x = 1`.

Main results:

* `Jcost_cosh_add_identity`, `jcost_hasLogCurvature_one`: the canonical cost `J`
  satisfies both conditions, so they are not empty;
* `logCurvature_forces_normalized`: the two conditions force `F 1 = 0`;
* `dAlembert_continuous_of_log_curvature`: a d'Alembert solution with a log
  curvature is continuous;
* `deriv2_of_logCurvature`: for a smooth function with value `1` and first
  derivative `0` at the origin, unit log curvature gives second derivative `1`
  there.
-/

namespace RecognitionPhysics
namespace Cost
namespace FunctionalEquation

open Real

/-! ## Log coordinates -/

/-- Log-coordinate reparametrization: `G_F t = F (exp t)` -/
@[simp] noncomputable def G (F : ℝ → ℝ) (t : ℝ) : ℝ := F (Real.exp t)

/-- Convenience reparametrization: `H_F t = G_F t + 1`. -/
@[simp] noncomputable def H (F : ℝ → ℝ) (t : ℝ) : ℝ := G F t + 1

/-- The cosh-type functional identity for `G_F`. -/
def CoshAddIdentity (F : ℝ → ℝ) : Prop :=
  ∀ t u : ℝ,
    G F (t+u) + G F (t-u) = 2 * (G F t * G F u) + 2 * (G F t + G F u)

/-- In log coordinates the canonical cost is `cosh - 1`. -/
theorem Jcost_G_eq_cosh_sub_one (t : ℝ) : G Cost.Jcost t = Real.cosh t - 1 := by
  simp only [G, Jcost]
  -- Jcost(exp t) = (exp t + exp(-t))/2 - 1 = cosh t - 1
  have h1 : (Real.exp t)⁻¹ = Real.exp (-t) := by simp [Real.exp_neg]
  rw [h1, Real.cosh_eq]

/-- The canonical cost satisfies the cosh-type addition identity. -/
theorem Jcost_cosh_add_identity : CoshAddIdentity Cost.Jcost := by
  intro t u
  simp only [G, Jcost]
  -- Use exp(t+u) = exp(t)*exp(u) and exp(t-u) = exp(t)/exp(u)
  have he1 : Real.exp (t + u) = Real.exp t * Real.exp u := Real.exp_add t u
  have he2 : Real.exp (t - u) = Real.exp t / Real.exp u := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
    ring
  have hpos_t : Real.exp t > 0 := Real.exp_pos t
  have hpos_u : Real.exp u > 0 := Real.exp_pos u
  have hne_t : Real.exp t ≠ 0 := hpos_t.ne'
  have hne_u : Real.exp u ≠ 0 := hpos_u.ne'
  rw [he1, he2]
  field_simp
  ring

/-! ## Log curvature -/

/-- The log curvature of `H` at the origin: the limit of `2 * (H t - 1) / t²`
as `t → 0`, taken on the punctured neighbourhood filter.

The puncture matters. Division in Lean is total with `x / 0 = 0`, so the
quotient takes the value `0` at `t = 0`. On the full neighbourhood filter the
limit would therefore be forced to equal `0`, and the condition `κ = 1` could
never hold; see `hasLogCurvature_full_filter_forces_zero`. -/
def HasLogCurvature (H : ℝ → ℝ) (κ : ℝ) : Prop :=
  Filter.Tendsto (fun t => 2 * (H t - 1) / t^2)
    (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)) (nhds κ)

/-- If the curvature quotient converges on the full neighbourhood filter of the
origin, its limit is `0`. This is why `HasLogCurvature` is stated on the
punctured filter: the unpunctured version of `κ = 1` is satisfied by no
function at all. -/
theorem hasLogCurvature_full_filter_forces_zero (Hf : ℝ → ℝ) (κ : ℝ)
    (h : Filter.Tendsto (fun t => 2 * (Hf t - 1) / t^2) (nhds 0) (nhds κ)) :
    κ = 0 := by
  have h1 : Filter.Tendsto (fun t : ℝ => 2 * (Hf t - 1) / t ^ 2)
      (pure 0) (nhds κ) := h.mono_left (pure_le_nhds 0)
  have h2 : Filter.Tendsto (fun t : ℝ => 2 * (Hf t - 1) / t ^ 2)
      (pure 0) (nhds (2 * (Hf 0 - 1) / (0 : ℝ) ^ 2)) := tendsto_pure_nhds _ _
  have h3 := tendsto_nhds_unique h2 h1
  simpa using h3.symm

lemma sub_one_eq_mul_ratio (H : ℝ → ℝ) (h_one : H 0 = 1) (t : ℝ) :
  H t - 1 = (t^2 / 2) * (2 * (H t - 1) / t^2) := by
  by_cases ht : t = 0
  · subst ht
    simp [h_one]
  · field_simp [ht]

/-- A log curvature together with `H 0 = 1` gives the two-sided limit
`H t → 1` at the origin. The curvature condition lives on the punctured filter,
so the value at the origin comes from `h_one`. -/
lemma tendsto_H_one_of_log_curvature
  (H : ℝ → ℝ) (h_one : H 0 = 1) {κ : ℝ} (h_calib : HasLogCurvature H κ) :
  Filter.Tendsto H (nhds 0) (nhds 1) := by
  have h_t2_div :
      Filter.Tendsto (fun t : ℝ => t^2 / 2) (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ))
        (nhds (0 : ℝ)) := by
    have hfull : Filter.Tendsto (fun t : ℝ => t^2 / 2) (nhds (0 : ℝ)) (nhds (0 : ℝ)) := by
      simpa using ((continuous_pow 2).div_const 2).tendsto (0 : ℝ)
    exact hfull.mono_left nhdsWithin_le_nhds
  have h_prod :
      Filter.Tendsto (fun t => (t^2 / 2) * (2 * (H t - 1) / t^2))
        (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)) (nhds ((0 : ℝ) * κ)) :=
    h_t2_div.mul h_calib
  have h_sub :
      Filter.Tendsto (fun t => H t - 1) (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ))
        (nhds (0 : ℝ)) := by
    have h_congr : ∀ t : ℝ, (t^2 / 2) * (2 * (H t - 1) / t^2) = H t - 1 :=
      fun t => (sub_one_eq_mul_ratio H h_one t).symm
    simpa using (Filter.Tendsto.congr h_congr h_prod)
  have h_punct :
      Filter.Tendsto H (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)) (nhds 1) := by
    have h_const : Filter.Tendsto (fun _ : ℝ => (1 : ℝ))
        (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)) (nhds (1 : ℝ)) := tendsto_const_nhds
    simpa using h_sub.add h_const
  have h_cw : ContinuousWithinAt H ({(0 : ℝ)}ᶜ) 0 := by
    unfold ContinuousWithinAt
    rw [h_one]
    exact h_punct
  have h_ca : ContinuousAt H 0 := continuousWithinAt_compl_self.mp h_cw
  have h := h_ca.tendsto
  rwa [h_one] at h

/-- A d'Alembert solution with `H 0 = 1` that has a log curvature is continuous
everywhere. Continuity is a conclusion here, not a premise. -/
theorem dAlembert_continuous_of_log_curvature
  (H : ℝ → ℝ)
  (h_one : H 0 = 1)
  (h_dAlembert : ∀ t u, H (t+u) + H (t-u) = 2 * H t * H u)
  {κ : ℝ} (h_calib : HasLogCurvature H κ) :
  Continuous H := by
  refine continuous_iff_continuousAt.2 ?_
  intro t
  have h_lim_H : Filter.Tendsto H (nhds 0) (nhds 1) :=
    tendsto_H_one_of_log_curvature H h_one h_calib
  have h_sum :
      Filter.Tendsto (fun u => H (t+u) + H (t-u)) (nhds 0) (nhds (2 * H t)) := by
    have h_prod : Filter.Tendsto (fun u => (2 * H t) * H u) (nhds 0)
        (nhds ((2 * H t) * (1 : ℝ))) := (tendsto_const_nhds.mul h_lim_H)
    have h_prod' : Filter.Tendsto (fun u => 2 * H t * H u) (nhds 0) (nhds (2 * H t)) := by
      simpa [mul_assoc] using h_prod
    have h_eq : (fun u => H (t+u) + H (t-u)) = fun u => 2 * H t * H u := by
      funext u
      exact h_dAlembert t u
    simpa [h_eq] using h_prod'
  have h_diff_sq :
      Filter.Tendsto (fun u => (H (t+u) - H (t-u))^2) (nhds 0) (nhds (0 : ℝ)) := by
    have h_u_sq : Filter.Tendsto (fun u => (H u)^2) (nhds 0) (nhds ((1 : ℝ)^2)) := by
      simpa [pow_two] using h_lim_H.mul h_lim_H
    have h_u_sq_sub : Filter.Tendsto (fun u => (H u)^2 - 1) (nhds 0) (nhds (0 : ℝ)) := by
      have h_const : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (nhds 0) (nhds (1 : ℝ)) :=
        tendsto_const_nhds
      simpa using h_u_sq.sub h_const
    have h_const :
        Filter.Tendsto (fun _ : ℝ => 4 * ((H t)^2 - 1)) (nhds 0)
          (nhds (4 * ((H t)^2 - 1))) := tendsto_const_nhds
    have h_mul :
        Filter.Tendsto (fun u => (4 * ((H t)^2 - 1)) * ((H u)^2 - 1)) (nhds 0)
          (nhds (4 * ((H t)^2 - 1) * (0 : ℝ))) := h_const.mul h_u_sq_sub
    have h_eq :
        (fun u => (H (t+u) - H (t-u))^2) =
          (fun u => 4 * ((H t)^2 - 1) * ((H u)^2 - 1)) := by
      funext u
      exact dAlembert_diff_square H h_one h_dAlembert t u
    simpa [h_eq] using h_mul
  have h_abs :
      Filter.Tendsto (fun u => |H (t+u) - H (t-u)|) (nhds 0) (nhds (0 : ℝ)) := by
    have h_sqrt :
        Filter.Tendsto (fun u => Real.sqrt ((H (t+u) - H (t-u))^2)) (nhds 0)
          (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp h_diff_sq
    simpa [Real.sqrt_sq_eq_abs] using h_sqrt
  have h_diff :
      Filter.Tendsto (fun u => H (t+u) - H (t-u)) (nhds 0) (nhds (0 : ℝ)) :=
    (tendsto_zero_iff_abs_tendsto_zero (f := fun u => H (t+u) - H (t-u))).2 h_abs
  have h_sum_diff :
      Filter.Tendsto
        (fun u => (H (t+u) + H (t-u)) + (H (t+u) - H (t-u)))
        (nhds 0) (nhds ((2 * H t) + (0 : ℝ))) := h_sum.add h_diff
  have h_twice : Filter.Tendsto (fun u => 2 * H (t+u)) (nhds 0) (nhds (2 * H t)) := by
    have h_sum_diff' :
        Filter.Tendsto
          (fun u => H (t+u) + H (t+u))
          (nhds 0) (nhds (2 * H t)) := by
      have h_eq :
          (fun u => (H (t+u) + H (t-u)) + (H (t+u) - H (t-u))) =
            (fun u => H (t+u) + H (t+u)) := by
        funext u
        ring
      have h_sum_diff'' :
          Filter.Tendsto
            (fun u => (H (t+u) + H (t-u)) + (H (t+u) - H (t-u)))
            (nhds 0) (nhds (2 * H t)) := by
        simpa using h_sum_diff
      simpa [h_eq] using h_sum_diff''
    simpa [two_mul] using h_sum_diff'
  have h_half :
      Filter.Tendsto (fun u => (2 * H (t+u)) / 2) (nhds 0) (nhds ((2 * H t) / 2)) := by
    have h_const : Filter.Tendsto (fun _ : ℝ => (1 / 2 : ℝ)) (nhds 0) (nhds (1 / 2 : ℝ)) :=
      tendsto_const_nhds
    simpa [div_eq_mul_inv] using h_twice.mul h_const
  have h_at0 : Filter.Tendsto (fun u => H (t+u)) (nhds 0) (nhds (H t)) := by
    simpa using h_half
  have h_map :
      Filter.Tendsto H (Filter.map (fun u => t + u) (nhds 0)) (nhds (H t)) :=
    (Filter.tendsto_map'_iff).2 h_at0
  have h_tendsto : Filter.Tendsto H (nhds t) (nhds (H t)) := by
    simpa [map_add_left_nhds_zero] using h_map
  exact h_tendsto

/-! ## The composition law -/

/-- Normalization: `F 1 = 0`. -/
def IsNormalized (F : ℝ → ℝ) : Prop := F 1 = 0

/-- The composition law: for all `x, y > 0`,
`F (x * y) + F (x / y) = 2 * F x * F y + 2 * F x + 2 * F y`. -/
def SatisfiesCompositionLaw (F : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    F (x * y) + F (x / y) = 2 * F x * F y + 2 * F x + 2 * F y

/-- The composition law on `F` is equivalent to the cosh-type addition identity
on `G F`, through the substitution `x = exp t`, `y = exp u`. -/
theorem composition_law_equiv_coshAdd (F : ℝ → ℝ) :
    SatisfiesCompositionLaw F ↔ CoshAddIdentity F := by
  constructor
  · intro hComp t u
    have hexp_t_pos : 0 < Real.exp t := Real.exp_pos t
    have hexp_u_pos : 0 < Real.exp u := Real.exp_pos u
    have h := hComp (Real.exp t) (Real.exp u) hexp_t_pos hexp_u_pos
    -- exp(t) * exp(u) = exp(t + u)
    have h1 : Real.exp t * Real.exp u = Real.exp (t + u) := (Real.exp_add t u).symm
    -- exp(t) / exp(u) = exp(t - u)
    have h2 : Real.exp t / Real.exp u = Real.exp (t - u) := by
      rw [div_eq_mul_inv, ← Real.exp_neg u, ← Real.exp_add, sub_eq_add_neg]
    simp only [G, h1, h2] at h ⊢
    linarith
  · intro hCosh x y hx hy
    let t := Real.log x
    let u := Real.log y
    have hx_eq : x = Real.exp t := (Real.exp_log hx).symm
    have hy_eq : y = Real.exp u := (Real.exp_log hy).symm
    have h := hCosh t u
    simp only [G] at h
    rw [hx_eq, hy_eq]
    rw [← Real.exp_add, ← Real.exp_sub]
    -- h : F (exp (t + u)) + F (exp (t - u)) = 2 * (F (exp t) * F (exp u)) + 2 * (F (exp t) + F (exp u))
    -- Goal: F (exp (t + u)) + F (exp (t - u)) = 2 * F (exp t) * F (exp u) + 2 * F (exp t) + 2 * F (exp u)
    calc F (Real.exp (t + u)) + F (Real.exp (t - u))
        = 2 * (F (Real.exp t) * F (Real.exp u)) + 2 * (F (Real.exp t) + F (Real.exp u)) := h
      _ = 2 * F (Real.exp t) * F (Real.exp u) + 2 * F (Real.exp t) + 2 * F (Real.exp u) := by ring

/-- The canonical cost satisfies the composition law. -/
theorem Jcost_satisfies_composition_law : SatisfiesCompositionLaw Cost.Jcost :=
  (composition_law_equiv_coshAdd Cost.Jcost).mpr Jcost_cosh_add_identity

/-- The composition law together with unit log curvature force normalization.
The composition law at `y = 1` gives `F 1 * (F x + 1) = 0`, so either `F 1 = 0`
or `F` is constantly `-1`; the constant has `H ≡ 0`, whose curvature quotient is
negative throughout a punctured neighbourhood and so cannot tend to `1`. -/
theorem logCurvature_forces_normalized (F : ℝ → ℝ)
    (hComp : SatisfiesCompositionLaw F) (hκ : HasLogCurvature (H F) 1) :
    IsNormalized F := by
  by_contra hne
  have hconst : ∀ x : ℝ, 0 < x → F x = -1 := by
    intro x hx
    have h := hComp x 1 hx one_pos
    rw [mul_one, div_one] at h
    have hquad : F 1 * (F x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hquad with h1 | h2
    · exact absurd h1 hne
    · linarith
  have hH : ∀ t : ℝ, H F t = 0 := by
    intro t
    have hx := hconst (Real.exp t) (Real.exp_pos t)
    simp [H, G, hx]
  have hgt : ∀ᶠ t in nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ),
      (1 / 2 : ℝ) < 2 * (H F t - 1) / t ^ 2 :=
    hκ.eventually (eventually_gt_nhds (by norm_num))
  have hne0 : ∀ᶠ t in nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ), t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht using ht
  obtain ⟨t, hgt', ht0⟩ := (hgt.and hne0).exists
  have ht2 : 0 < t ^ 2 := by positivity
  have hneg : 2 * (H F t - 1) / t ^ 2 < 0 := by
    rw [hH t]
    exact div_neg_of_neg_of_pos (by norm_num) ht2
  linarith

/-- For a smooth function with `Hf 0 = 1` and vanishing first derivative, the
log curvature exists and equals the second derivative at the origin. This is
one application of l'Hôpital's rule. -/
theorem logCurvature_eq_deriv2 (Hf : ℝ → ℝ) (hsm : ContDiff ℝ ⊤ Hf)
    (h1 : Hf 0 = 1) (hd0 : deriv Hf 0 = 0) :
    HasLogCurvature Hf (deriv (deriv Hf) 0) := by
  have h2 : ContDiff ℝ 2 Hf := hsm.of_le (by exact_mod_cast le_top)
  have hderiv_diff : Differentiable ℝ (deriv Hf) := by
    have h3 := h2
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h3
    rw [contDiff_succ_iff_deriv] at h3
    exact h3.2.2.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hdiffHf : Differentiable ℝ Hf :=
    h2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hd2 : HasDerivAt (deriv Hf) (deriv (deriv Hf) 0) 0 :=
    (hderiv_diff 0).hasDerivAt
  have hslope :
      Filter.Tendsto (fun t : ℝ => deriv Hf t / t)
        (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)) (nhds (deriv (deriv Hf) 0)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hd2
    have hsl : ∀ t : ℝ, slope (deriv Hf) 0 t = deriv Hf t / t := by
      intro t
      simp [slope_def_field, hd0]
    exact Filter.Tendsto.congr hsl h
  have hnum : Filter.Tendsto (fun t : ℝ => 2 * (Hf t - 1))
      (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)) (nhds 0) := by
    have hcont : Filter.Tendsto Hf (nhds (0 : ℝ)) (nhds (Hf 0)) :=
      hdiffHf.continuous.tendsto 0
    have hconst : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) (nhds (0 : ℝ)) (nhds 1) :=
      tendsto_const_nhds
    have hsub : Filter.Tendsto (fun t : ℝ => Hf t - 1) (nhds (0 : ℝ))
        (nhds (Hf 0 - 1)) := hcont.sub hconst
    have hmul : Filter.Tendsto (fun t : ℝ => 2 * (Hf t - 1)) (nhds (0 : ℝ))
        (nhds (2 * (Hf 0 - 1))) := hsub.const_mul (2 : ℝ)
    rw [h1] at hmul
    simpa using hmul.mono_left nhdsWithin_le_nhds
  have hden : Filter.Tendsto (fun t : ℝ => t ^ 2)
      (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)) (nhds 0) := by
    have h := (continuous_pow 2).tendsto (0 : ℝ)
    simpa using h.mono_left nhdsWithin_le_nhds
  have hff' : ∀ᶠ t in nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ),
      HasDerivAt (fun s : ℝ => 2 * (Hf s - 1)) (2 * deriv Hf t) t := by
    filter_upwards with t
    simpa using ((hdiffHf t).hasDerivAt.sub_const 1).const_mul (2 : ℝ)
  have hgg' : ∀ᶠ t in nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ),
      HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    filter_upwards with t
    simpa [mul_comm] using hasDerivAt_pow 2 t
  have hg'ne : ∀ᶠ t in nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ), (2 : ℝ) * t ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ht
    positivity
  have hdiv :
      Filter.Tendsto (fun t : ℝ => (2 * deriv Hf t) / (2 * t))
        (nhdsWithin (0 : ℝ) ({(0 : ℝ)}ᶜ)) (nhds (deriv (deriv Hf) 0)) := by
    refine Filter.Tendsto.congr' ?_ hslope
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htne : t ≠ 0 := ht
    field_simp
  exact HasDerivAt.lhopital_zero_nhdsNE hff' hgg' hg'ne hnum hden hdiv

/-- Unit log curvature pins the second derivative at the origin. -/
theorem deriv2_of_logCurvature (Hf : ℝ → ℝ) (hsm : ContDiff ℝ ⊤ Hf)
    (h1 : Hf 0 = 1) (hd0 : deriv Hf 0 = 0) (hκ : HasLogCurvature Hf 1) :
    deriv (deriv Hf) 0 = 1 :=
  tendsto_nhds_unique (logCurvature_eq_deriv2 Hf hsm h1 hd0) hκ

/-- The canonical cost has unit log curvature. Together with
`Jcost_satisfies_composition_law` this shows that the two premises of the
uniqueness theorem are satisfiable. -/
theorem jcost_hasLogCurvature_one : HasLogCurvature (H Cost.Jcost) 1 := by
  have hfun : H Cost.Jcost = Real.cosh := by
    funext t
    have h := Jcost_G_eq_cosh_sub_one t
    simp only [H]
    linarith [h]
  have hd0 : deriv Real.cosh 0 = 0 := by
    rw [Real.deriv_cosh]; exact Real.sinh_zero
  have hd2 : deriv (deriv Real.cosh) 0 = 1 := by
    rw [Real.deriv_cosh, Real.deriv_sinh]; exact Real.cosh_zero
  have h := logCurvature_eq_deriv2 Real.cosh Real.contDiff_cosh Real.cosh_zero hd0
  rw [hd2] at h
  rwa [hfun]

end FunctionalEquation
end Cost
end RecognitionPhysics
