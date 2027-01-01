import Mathlib
import RecognitionPhysics.Derivation.Foundation.TurningKept.TurnPairing
import RecognitionPhysics.Derivation.Foundation.TurningKept.WholeSteps

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RecognitionPhysics.Derivation.Foundation.TurningKept

open Matrix

section Relabel

variable {G : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]

theorem relabel_mul (ρ σ : G ≃+ G) : relabel ρ * relabel σ = relabel (ρ.trans σ) := by
  ext x y
  simp only [Matrix.mul_apply, relabel, AddEquiv.trans_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (ρ x)]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem relabel_refl : relabel (AddEquiv.refl G) = 1 := by
  ext x y
  simp [relabel, Matrix.one_apply, eq_comm]

end Relabel

variable (N : ℕ) [NeZero N]

theorem quarterZ_four (d : Cell N) : quarterZ N (quarterZ N (quarterZ N (quarterZ N d))) = d := by
  obtain ⟨a, b, c⟩ := d
  simp [quarterZ]

theorem relabel_quarterZ_pow_four : relabel (quarterZ N) ^ 4 = 1 := by
  have e : relabel (quarterZ N) ^ 4 =
      relabel ((quarterZ N).trans ((quarterZ N).trans ((quarterZ N).trans (quarterZ N)))) := by
    rw [pow_succ, pow_succ, pow_succ, pow_one, relabel_mul, relabel_mul, relabel_mul]
    congr 1
  rw [e]
  have h : (quarterZ N).trans ((quarterZ N).trans ((quarterZ N).trans (quarterZ N))) = AddEquiv.refl (Cell N) := by
    ext d
    · simp only [AddEquiv.trans_apply, AddEquiv.refl_apply]; rw [quarterZ_four]
    · simp only [AddEquiv.trans_apply, AddEquiv.refl_apply]; rw [quarterZ_four]
    · simp only [AddEquiv.trans_apply, AddEquiv.refl_apply]; rw [quarterZ_four]
  rw [h, relabel_refl]

theorem six_sector_kept (lam : ℂ) (p c : Cell N → ℂ)
    (hp : (relabel (quarterZ N)).map (algebraMap ℝ ℂ) *ᵥ p = lam • p)
    (hc : (relabel (quarterZ N)).map (algebraMap ℝ ℂ) *ᵥ c = lam • c) (hc0 : c ≠ 0) :
    (∀ t, (relabel (quarterZ N)).map (algebraMap ℝ ℂ) *ᵥ (runC ((lawOf (sixW N)).map (algebraMap ℝ ℂ)) p c t).2 =
        lam • (runC ((lawOf (sixW N)).map (algebraMap ℝ ℂ)) p c t).2) ∧
      ∃ m : ℕ, m < 4 ∧ lam = Complex.exp (2 * Real.pi * Complex.I * m / 4) := by
  have hcomm : relabel (quarterZ N) * lawOf (sixW N) = lawOf (sixW N) * relabel (quarterZ N) :=
    (relabel_commute_iff (quarterZ N) (sixW N)).mpr (six_quarter_turn_z N)
  have hcommC : (relabel (quarterZ N)).map (algebraMap ℝ ℂ) * (lawOf (sixW N)).map (algebraMap ℝ ℂ) =
      (lawOf (sixW N)).map (algebraMap ℝ ℂ) * (relabel (quarterZ N)).map (algebraMap ℝ ℂ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hcomm]
  have hpow : ((relabel (quarterZ N)).map (algebraMap ℝ ℂ)) ^ 4 = 1 := by
    rw [← Matrix.map_pow, relabel_quarterZ_pow_four, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨fun t => (sector_run _ _ hcommC lam p c hp hc t).2, ?_⟩
  have h := sector_root_of_unity _ 4 (by norm_num) hpow lam c hc0 hc
  simpa using h

end RecognitionPhysics.Derivation.Foundation.TurningKept
