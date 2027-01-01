import RecognitionPhysics.Derivation.Cost.FunctionalEquation

open Classical
open Real
open RecognitionPhysics.Derivation.Cost.FunctionalEquation

namespace RecognitionPhysics.Derivation
namespace Cost
namespace OdeIcEpsTwoObjectStability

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

theorem ode_solution_ic_basis (H : ℝ → ℝ)
    (hC2 : ContDiff ℝ 2 H)
    (hODE : ∀ t, deriv (deriv H) t = H t) :
    ∀ t, H t = H 0 * cosh t + deriv H 0 * sinh t := by
  set a : ℝ := H 0 - 1
  set b : ℝ := deriv H 0
  set corr : ℝ → ℝ := fun t => a * cosh t + b * sinh t
  set Ĥ : ℝ → ℝ := fun t => H t - corr t
  have hcoshC2 : ContDiff ℝ 2 cosh := Real.contDiff_cosh.of_le le_top
  have hsinhC2 : ContDiff ℝ 2 sinh := Real.contDiff_sinh.of_le le_top
  have hcorrC2 : ContDiff ℝ 2 corr :=
    (contDiff_const.mul hcoshC2).add (contDiff_const.mul hsinhC2)
  have hĤC2 : ContDiff ℝ 2 Ĥ := hC2.sub hcorrC2
  have hcorrODE : ∀ t, deriv (deriv corr) t = corr t := by
    intro t
    simpa [corr] using corr_second_deriv a b t
  have hĤODE : ∀ t, deriv (deriv Ĥ) t = Ĥ t := by
    intro t
    have hHdiff : Differentiable ℝ H :=
      hC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
    have hcorrDiff : Differentiable ℝ corr :=
      hcorrC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)
    have hderiv1 : deriv Ĥ = fun s => deriv H s - deriv corr s := by
      ext s
      exact deriv_sub hHdiff.differentiableAt hcorrDiff.differentiableAt
    have hHC1 : ContDiff ℝ 1 (deriv H) := by
      have h := hC2
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h
      exact (contDiff_succ_iff_deriv.mp h).2.2
    have hcorrC1 : ContDiff ℝ 1 (deriv corr) := by
      have h := hcorrC2
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl] at h
      exact (contDiff_succ_iff_deriv.mp h).2.2
    have hderiv2 : deriv (deriv Ĥ) t = deriv (deriv H) t - deriv (deriv corr) t := by
      rw [hderiv1]
      exact deriv_sub
        (hHC1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt)
        (hcorrC1.differentiable (by decide : (1 : WithTop ℕ∞) ≠ 0) |>.differentiableAt)
    calc
      deriv (deriv Ĥ) t = deriv (deriv H) t - deriv (deriv corr) t := hderiv2
      _ = H t - corr t := by rw [hODE t, hcorrODE t]
      _ = Ĥ t := rfl
  have hĤ0 : Ĥ 0 = 1 := by
    simp [Ĥ, corr, a, cosh_zero, sinh_zero]
  have hĤd0 : deriv Ĥ 0 = 0 := by
    have hHdiff : DifferentiableAt ℝ H 0 :=
      (hC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hcorrDiff : DifferentiableAt ℝ corr 0 :=
      (hcorrC2.differentiable (by decide : (2 : WithTop ℕ∞) ≠ 0)).differentiableAt
    have hderiv1 : deriv Ĥ 0 = deriv H 0 - deriv corr 0 :=
      deriv_sub hHdiff hcorrDiff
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
    have : deriv Ĥ 0 = deriv H 0 - b := by rw [hderiv1, hcorr']
    simp [this, b]
  have h_cont_hyp : ((∀ t, deriv (deriv Ĥ) t = Ĥ t) → Continuous Ĥ) :=
    fun _ => hĤC2.continuous
  have h_diff_hyp : ((∀ t, deriv (deriv Ĥ) t = Ĥ t) → Continuous Ĥ → Differentiable ℝ Ĥ) :=
    fun _ _ =>
      (hĤC2.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).differentiable
        (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have h_boot_hyp : ((∀ t, deriv (deriv Ĥ) t = Ĥ t) → Continuous Ĥ → Differentiable ℝ Ĥ → ContDiff ℝ 2 Ĥ) :=
    fun _ _ _ => hĤC2
  have hĤ_eq : ∀ t, Ĥ t = cosh t :=
    ode_cosh_uniqueness Ĥ hĤODE hĤ0 hĤd0 h_cont_hyp h_diff_hyp h_boot_hyp
  intro t
  have ht : H t - corr t = cosh t := hĤ_eq t
  have : H t = cosh t + corr t := by linarith

  calc
    H t = cosh t + a * cosh t + b * sinh t := by
      simp only [corr] at this; linarith
    _ = (1 + a) * cosh t + b * sinh t := by ring
    _ = H 0 * cosh t + deriv H 0 * sinh t := by
      simp [a, b]

theorem ode_ic_eps_two_object_stability
    (ε : ℝ) (_hε : 0 ≤ ε)
    (H F : ℝ → ℝ)
    (hHC2 : ContDiff ℝ 2 H) (hFC2 : ContDiff ℝ 2 F)
    (hHODE : ∀ t, deriv (deriv H) t = H t)
    (hFODE : ∀ t, deriv (deriv F) t = F t)
    (hH0 : |H 0 - 1| ≤ ε) (hHd0 : |deriv H 0| ≤ ε)
    (hF0 : |F 0 - 1| ≤ ε) (hFd0 : |deriv F 0| ≤ ε) :
    ∀ t, |H t - F t| ≤ 2 * ε * (cosh t + |sinh t|) := by
  intro t
  have hHrep := ode_solution_ic_basis H hHC2 hHODE t
  have hFrep := ode_solution_ic_basis F hFC2 hFODE t
  have hcosh_nonneg : 0 ≤ cosh t := (cosh_pos t).le
  have hHclose : |H t - cosh t| ≤ ε * (cosh t + |sinh t|) := by
    have hrew : H t - cosh t = (H 0 - 1) * cosh t + deriv H 0 * sinh t := by
      linarith [hHrep]
    rw [hrew]
    calc
      |(H 0 - 1) * cosh t + deriv H 0 * sinh t|
          ≤ |(H 0 - 1) * cosh t| + |deriv H 0 * sinh t| := abs_add_le _ _
      _ = |H 0 - 1| * |cosh t| + |deriv H 0| * |sinh t| := by
            rw [abs_mul, abs_mul]
      _ = |H 0 - 1| * cosh t + |deriv H 0| * |sinh t| := by
            rw [abs_of_nonneg hcosh_nonneg]
      _ ≤ ε * cosh t + ε * |sinh t| := by gcongr
      _ = ε * (cosh t + |sinh t|) := by ring
  have hFclose : |F t - cosh t| ≤ ε * (cosh t + |sinh t|) := by
    have hrew : F t - cosh t = (F 0 - 1) * cosh t + deriv F 0 * sinh t := by
      linarith [hFrep]
    rw [hrew]
    calc
      |(F 0 - 1) * cosh t + deriv F 0 * sinh t|
          ≤ |(F 0 - 1) * cosh t| + |deriv F 0 * sinh t| := abs_add_le _ _
      _ = |F 0 - 1| * |cosh t| + |deriv F 0| * |sinh t| := by
            rw [abs_mul, abs_mul]
      _ = |F 0 - 1| * cosh t + |deriv F 0| * |sinh t| := by
            rw [abs_of_nonneg hcosh_nonneg]
      _ ≤ ε * cosh t + ε * |sinh t| := by gcongr
      _ = ε * (cosh t + |sinh t|) := by ring
  have htri : |H t - F t| ≤ |H t - cosh t| + |F t - cosh t| := by
    calc
      |H t - F t| = |(H t - cosh t) - (F t - cosh t)| := by ring_nf
      _ ≤ |H t - cosh t| + |F t - cosh t| := abs_sub _ _
  nlinarith [hHclose, hFclose, htri]

end

end OdeIcEpsTwoObjectStability
end Cost
end RecognitionPhysics.Derivation
