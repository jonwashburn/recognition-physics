import RecognitionPhysics.Derivation.Quantum.ModeFlow

/-!
# A reversible step whose interpolations must increase mode cost

The public cyclic shift meets the full discrete cost condition.
Every continuous group interpolation of its channel incurs a strict
increase for some fully occupied normalized input at each irrational
time. The input may depend on the interpolation and the time.
-/

namespace RecognitionPhysics.Derivation.Quantum.ModeFlow

open Matrix Generator UnitaryStep ModeCost Foundation.ComplexStructureForcing
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open scoped Matrix.Norms.L2Operator

noncomputable section

def tick : UnitaryEvolution where
  evolve := shift
  preserves_inner f g := by
    simp [inner8,Fin.sum_univ_eight,shift,nextIdx]
    ring
  cost_nonincreasing f := by
    apply le_of_eq
    simp [totalModeCost,Fin.sum_univ_eight,shift,nextIdx]
    ring

theorem same_magnitudes {A : Type} [Fintype A] {K : A → WaveMatrix} {U V : WaveMatrix}
    (hu : Implements K U) (hv : Implements K V) (f : Signal8) (i : Fin 8) :
    ‖(U *ᵥ f) i‖ = ‖(V *ᵥ f) i‖ := by
  let X := vecMulVec f (star f)
  have h : U * X * Uᴴ = V * X * Vᴴ := (hu.2.2.1 X).symm.trans (hv.2.2.1 X)
  simp only [X,mul_vecMulVec,vecMulVec_mul,← star_mulVec] at h
  have e := congrArg (fun M : WaveMatrix => ‖M i i‖) h
  simp only [vecMulVec_apply,Pi.star_apply,norm_mul,norm_star] at e
  nlinarith [norm_nonneg ((U *ᵥ f) i),norm_nonneg ((V *ᵥ f) i)]

theorem tick_boundary :
    ∃ K : Fin 1 → WaveMatrix, KrausTracePreserving K ∧ FullRecoveryTarget K ∧
      (∃ U, Implements K U ∧ ∀ f, U *ᵥ f = shift f) ∧
      (∃ H W, Interpolation K H W) ∧
      ∀ H W, Interpolation K H W →
        (∀ f, totalModeCost (W 1 *ᵥ f) = totalModeCost f) ∧
        ∀ θ : ℝ, Irrational θ → ∃ f : Signal8, Physics.BornRule.IsNormalized f ∧
          Occupied f ∧ Occupied (W θ *ᵥ f) ∧ totalModeCost f < totalModeCost (W θ *ᵥ f) := by
  obtain ⟨U,hu,_,he,hc⟩ := evolution_form tick
  let K : Fin 1 → WaveMatrix := fun _ => U
  have hk : Implements K U := implements_of_report hu (fun X => by simp [K,krausReport])
  refine ⟨K,by simp [K,KrausTracePreserving,hu],hk.recovers,⟨U,hk,fun f => (he f).symm⟩,
    hk.interpolation,?_⟩
  intro H W hw
  have e (f : Signal8) (i : Fin 8) : ‖(W 1 *ᵥ f) i‖ = ‖tick.evolve f i‖ := by
    rw [he]
    exact same_magnitudes hw.2.1 hk f i
  have heq (f : Signal8) : totalModeCost (W 1 *ᵥ f) = totalModeCost f := by
    calc
      _ = totalModeCost (tick.evolve f) := by simp [totalModeCost,e]
      _ = _ := hc f
  refine ⟨heq,?_⟩
  intro θ hi
  by_contra! hθ
  have hd := (two_times_iff hw hi).mp ⟨fun f _ _ _ => (heq f).le,hθ⟩
  let f : Signal8 := Pi.single 1 1
  have en := (e f 0).symm.trans (constant_magnitudes hw hd 1 f 0)
  simp [tick,shift,nextIdx,f] at en

/-- Project onto the constant mode. A whole turn on this line
commutes with every test at integer times. -/
def mean : WaveMatrix := fun _ _ => 1 / 8

theorem mean_square : mean * mean = mean := by
  ext i j
  norm_num [Matrix.mul_apply,mean]

theorem turn_at {n : ℕ} {m : ℤ} {t : ℝ} (ht : t * n = m) :
    path ((n * (2 * Real.pi) : ℂ) • mean) t = 1 := by
  have hc : Continuous (splitScalar mean_square) := by
    change Continuous (fun x : ℂ × ℂ => x.1 • mean + x.2 • (1-mean))
    fun_prop
  have he := NormedSpace.map_exp ℝ (splitScalar mean_square) hc (m * (2 * Real.pi * Complex.I), 0)
  change ((_ : ℂ × ℂ).1 • mean + (_ : ℂ × ℂ).2 • (1-mean)) =
    NormedSpace.exp ℝ ((((m : ℂ) * (2 * Real.pi * Complex.I)) • mean + (0 : ℂ) • (1-mean))) at he
  simp only [Prod.fst_exp,Prod.snd_exp,NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ,
    ← Complex.exp_eq_exp_ℂ,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_zero,
    one_smul,zero_smul,add_zero,add_sub_cancel] at he
  have hn : (t : ℂ) * n = m := by exact_mod_cast ht
  rw [path,he]
  congr 1
  ext i j
  simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul,← hn]
  ring

/-- With a rational second time, even equality with the identity
at both samples leaves room for genuine mixing. -/
theorem rational_exception (q : ℚ) :
    ∃ H : WaveMatrix, Interpolation (fun _ : Fin 1 => 1) H (path H) ∧
      path H 1 = 1 ∧ path H q = 1 ∧ ¬ H.IsDiag ∧
      ∀ θ : ℝ, Irrational θ → ¬ Nonincreasing (path H θ) := by
  let H : WaveMatrix := ((q.den : ℂ) * (2 * Real.pi)) • mean
  have hh : H.IsHermitian := by
    ext i j
    simp [H,mean]
  have h1 : path H 1 = 1 := turn_at (m := q.den) (by simp)
  have hq : path H q = 1 := turn_at (m := q.num) (by
    rw [Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)])
  have hn : ¬ H.IsDiag := by
    intro hd
    have e := hd (show (0 : Fin 8) ≠ 1 by decide)
    norm_num [H,mean,q.den_ne_zero,Real.pi_ne_zero] at e
  have hw := loop hh h1
  refine ⟨H,hw,h1,hq,hn,?_⟩
  intro θ hi hθ
  exact hn ((two_times_iff hw hi).mp ⟨by rw [h1]; intro f _ _ _; simp,hθ⟩)

/-- A diagonal, nonscalar generator preserves all coordinate
probabilities but changes the channel on some matrices. -/
theorem phase_example :
    ∃ H : WaveMatrix, H.IsDiag ∧
      Interpolation (step (path H) 1) H (path H) ∧
      (∀ t, Nonincreasing (path H t)) ∧
      ∃ t X, action (path H) t X ≠ X := by
  let H := mode 0
  have hd : H.IsDiag := by intro i j hij; simp [H,mode,hij]
  have hh : H.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [H,mode]
    · simp [H,mode,h,Ne.symm h]
  have hw := path_step hh
  refine ⟨H,hd,hw,admissible hw hd,?_⟩
  by_contra! h
  have hf (t : ℝ) : SameAt (path H) (path 0) t := by
    intro X
    rw [h]
    simp [action,path]
  obtain ⟨c,hc⟩ := offset_of_agreement hw zero_loop hf
  have h0 := congrArg (fun M : WaveMatrix => M 0 0) hc
  have h1 := congrArg (fun M : WaveMatrix => M 1 1) hc
  have z : (0 : ℂ) = c := by simpa [H,mode] using h1
  have u : (1 : ℂ) = c := by simpa [H,mode] using h0
  exact zero_ne_one (z.trans u.symm)

end
end RecognitionPhysics.Derivation.Quantum.ModeFlow
