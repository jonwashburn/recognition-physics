import RecognitionPhysics.Derivation.Cost.FunctionalEquation

open Classical
open Real
open RecognitionPhysics.Derivation.Cost.FunctionalEquation

namespace RecognitionPhysics.Derivation
namespace Cost
namespace OdeZeroIcEpsTwoObjectStability

noncomputable section

private lemma cosh_mul_second_deriv (a : ℝ) :
    ∀ t, deriv (deriv (fun t => a * cosh t)) t = a * cosh t := by
  intro t
  have h1 : deriv (fun t => a * cosh t) = fun t => a * sinh t := by
    ext s
    rw [deriv_const_mul _ Real.differentiableAt_cosh]
    simp [Real.deriv_cosh]
  have h2 : deriv (fun t => a * sinh t) = fun t => a * cosh t := by
    ext s
    rw [deriv_const_mul _ Real.differentiableAt_sinh]
    simp [Real.deriv_sinh]
  rw [h1, h2]

private lemma sinh_mul_second_deriv (b : ℝ) :
    ∀ t, deriv (deriv (fun t => b * sinh t)) t = b * sinh t := by
  intro t
  have h1 : deriv (fun t => b * sinh t) = fun t => b * cosh t := by
    ext s
    rw [deriv_const_mul _ Real.differentiableAt_sinh]
    simp [Real.deriv_sinh]
  have h2 : deriv (fun t => b * cosh t) = fun t => b * sinh t := by
    ext s
    rw [deriv_const_mul _ Real.differentiableAt_cosh]
    simp [Real.deriv_cosh]
  rw [h1, h2]

private lemma corr_second_deriv (a b : ℝ) :
    ∀ t, deriv (deriv (fun t => a * cosh t + b * sinh t)) t =
      a * cosh t + b * sinh t := by
  intro t
  let f : ℝ → ℝ := fun t => a * cosh t
  let g : ℝ → ℝ := fun t => b * sinh t
  let hfg : ℝ → ℝ := fun t => a * cosh t + b * sinh t
  have hfg_eq : hfg = f + g := by
    ext s; simp [hfg, f, g, Pi.add_apply]
  have hfC2 : ContDiff ℝ 2 f :=
    contDiff_const.mul (Real.contDiff_cosh.of_le le_top)
  have hgC2 : ContDiff ℝ 2 g :=
    contDiff_const.mul (Real.contDiff_sinh.of_le le_top)
  have hfDiff : Differentiable ℝ f :=
    hfC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hgDiff : Differentiable ℝ g :=
    hgC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have h1 : deriv (f + g) = deriv f + deriv g := by
    ext s; exact deriv_add hfDiff.differentiableAt hgDiff.differentiableAt
  have hfC1 : ContDiff ℝ 1 (deriv f) := by
    have h := hfC2
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h
    exact (contDiff_succ_iff_deriv.mp h).2.2
  have hgC1 : ContDiff ℝ 1 (deriv g) := by
    have h := hgC2
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h
    exact (contDiff_succ_iff_deriv.mp h).2.2
  have h2 : deriv (deriv (f + g)) t = deriv (deriv f) t + deriv (deriv g) t := by
    rw [h1]
    exact deriv_add
      (hfC1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt)
      (hgC1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt)
  have : deriv (deriv hfg) t = a * cosh t + b * sinh t := by
    rw [hfg_eq, h2, cosh_mul_second_deriv a t, sinh_mul_second_deriv b t]
  simpa [hfg] using this

theorem ode_zero_solution_ic_basis (f : ℝ → ℝ)
    (hC2 : ContDiff ℝ 2 f)
    (hODE : ∀ t, deriv (deriv f) t = f t) :
    ∀ t, f t = f 0 * cosh t + deriv f 0 * sinh t := by
  set a : ℝ := f 0
  set b : ℝ := deriv f 0
  set corr : ℝ → ℝ := fun t => a * cosh t + b * sinh t
  set fHat : ℝ → ℝ := fun t => f t - corr t
  have hcoshC2 : ContDiff ℝ 2 cosh := Real.contDiff_cosh.of_le le_top
  have hsinhC2 : ContDiff ℝ 2 sinh := Real.contDiff_sinh.of_le le_top
  have hcorrC2 : ContDiff ℝ 2 corr :=
    (contDiff_const.mul hcoshC2).add (contDiff_const.mul hsinhC2)
  have hfHatC2 : ContDiff ℝ 2 fHat := hC2.sub hcorrC2
  have hcorrODE : ∀ t, deriv (deriv corr) t = corr t := by
    intro t
    simpa [corr] using corr_second_deriv a b t
  have hfHatODE : ∀ t, deriv (deriv fHat) t = fHat t := by
    intro t
    have hfDiff : Differentiable ℝ f :=
      hC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
    have hcorrDiff : Differentiable ℝ corr :=
      hcorrC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
    have hderiv1 : deriv fHat = fun s => deriv f s - deriv corr s := by
      ext s
      exact deriv_sub hfDiff.differentiableAt hcorrDiff.differentiableAt
    have hfC1 : ContDiff ℝ 1 (deriv f) := by
      have h := hC2
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h
      exact (contDiff_succ_iff_deriv.mp h).2.2
    have hcorrC1 : ContDiff ℝ 1 (deriv corr) := by
      have h := hcorrC2
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h
      exact (contDiff_succ_iff_deriv.mp h).2.2
    have hderiv2 : deriv (deriv fHat) t = deriv (deriv f) t - deriv (deriv corr) t := by
      rw [hderiv1]
      exact deriv_sub
        (hfC1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt)
        (hcorrC1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt)
    calc
      deriv (deriv fHat) t = deriv (deriv f) t - deriv (deriv corr) t := hderiv2
      _ = f t - corr t := by rw [hODE t, hcorrODE t]
      _ = fHat t := rfl
  have hfHat0 : fHat 0 = 0 := by
    simp [fHat, corr, a, cosh_zero, sinh_zero]
  have hfHatd0 : deriv fHat 0 = 0 := by
    have hfDiff : DifferentiableAt ℝ f 0 :=
      (hC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hcorrDiff : DifferentiableAt ℝ corr 0 :=
      (hcorrC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hderiv1 : deriv fHat 0 = deriv f 0 - deriv corr 0 :=
      deriv_sub hfDiff hcorrDiff
    have hcorr' : deriv corr 0 = b := by
      have hdiff_a : DifferentiableAt ℝ (fun t => a * cosh t) 0 :=
        ((contDiff_const.mul hcoshC2).differentiable
          (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
      have hdiff_b : DifferentiableAt ℝ (fun t => b * sinh t) 0 :=
        ((contDiff_const.mul hsinhC2).differentiable
          (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
      have hsum : deriv corr 0 =
          deriv (fun t => a * cosh t) 0 + deriv (fun t => b * sinh t) 0 := by
        simpa [corr] using deriv_add hdiff_a hdiff_b
      have ha' : deriv (fun t => a * cosh t) 0 = 0 := by
        rw [deriv_const_mul _ Real.differentiableAt_cosh]
        simp [Real.deriv_cosh, sinh_zero]
      have hb' : deriv (fun t => b * sinh t) 0 = b := by
        rw [deriv_const_mul _ Real.differentiableAt_sinh]
        simp [Real.deriv_sinh, cosh_zero]
      linarith [hsum, ha', hb']
    have : deriv fHat 0 = deriv f 0 - b := by rw [hderiv1, hcorr']
    simp [this, b]
  have hfHat_zero := ode_zero_uniqueness fHat hfHatC2 hfHatODE hfHat0 hfHatd0
  intro t
  have ht : f t - corr t = 0 := hfHat_zero t
  have : f t = corr t := by linarith
  simpa [corr, a, b] using this

theorem ode_zero_ic_eps_two_object_stability
    (ε : ℝ) (_hε : 0 ≤ ε)
    (f g : ℝ → ℝ)
    (hfC2 : ContDiff ℝ 2 f) (hgC2 : ContDiff ℝ 2 g)
    (hfODE : ∀ t, deriv (deriv f) t = f t)
    (hgODE : ∀ t, deriv (deriv g) t = g t)
    (hf0 : |f 0| ≤ ε) (hfd0 : |deriv f 0| ≤ ε)
    (hg0 : |g 0| ≤ ε) (hgd0 : |deriv g 0| ≤ ε) :
    ∀ t, |f t - g t| ≤ 2 * ε * (cosh t + |sinh t|) := by
  intro t
  have hfrep := ode_zero_solution_ic_basis f hfC2 hfODE t
  have hgrep := ode_zero_solution_ic_basis g hgC2 hgODE t
  have hcosh_nonneg : 0 ≤ cosh t := (cosh_pos t).le
  have hfbound : |f t| ≤ ε * (cosh t + |sinh t|) := by
    rw [hfrep]
    calc
      |f 0 * cosh t + deriv f 0 * sinh t|
          ≤ |f 0 * cosh t| + |deriv f 0 * sinh t| := abs_add_le _ _
      _ = |f 0| * |cosh t| + |deriv f 0| * |sinh t| := by
            rw [abs_mul, abs_mul]
      _ = |f 0| * cosh t + |deriv f 0| * |sinh t| := by
            rw [abs_of_nonneg hcosh_nonneg]
      _ ≤ ε * cosh t + ε * |sinh t| := by gcongr
      _ = ε * (cosh t + |sinh t|) := by ring
  have hgbound : |g t| ≤ ε * (cosh t + |sinh t|) := by
    rw [hgrep]
    calc
      |g 0 * cosh t + deriv g 0 * sinh t|
          ≤ |g 0 * cosh t| + |deriv g 0 * sinh t| := abs_add_le _ _
      _ = |g 0| * |cosh t| + |deriv g 0| * |sinh t| := by
            rw [abs_mul, abs_mul]
      _ = |g 0| * cosh t + |deriv g 0| * |sinh t| := by
            rw [abs_of_nonneg hcosh_nonneg]
      _ ≤ ε * cosh t + ε * |sinh t| := by gcongr
      _ = ε * (cosh t + |sinh t|) := by ring
  have htri : |f t - g t| ≤ |f t| + |g t| := abs_sub _ _
  nlinarith [hfbound, hgbound, htri]

end

end OdeZeroIcEpsTwoObjectStability
end Cost
end RecognitionPhysics.Derivation
