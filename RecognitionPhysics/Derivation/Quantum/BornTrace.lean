import RecognitionPhysics.Derivation.Quantum.BornResponse
import RecognitionPhysics.Derivation.Quantum.SharpRate

namespace RecognitionPhysics.Derivation.Quantum.BornBridge

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCriterion SharpRate
open Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {I O A R L J : Type} [Fintype I] [Fintype O] [Fintype A]
  [Fintype R] [Fintype L]

/-- B prepares ρ = BB†. C selects the outcome F = C†C. The Kraus
index, the outcome coordinate and the purification column are separate
coordinates of this branch. No trace probability is used in its definition. -/
def amplitudes (K : A → Matrix O I ℂ) (B : Matrix I L ℂ) (C : Matrix R O ℂ)
    (z : A × R × L) : ℂ := (C * K z.1 * B) z.2.1 z.2.2

private theorem row_energy (X : Matrix R L ℂ) :
    (∑ i, ∑ j, ‖X i j‖ ^ 2) = (X * Xᴴ).trace.re := by
  simp [Matrix.trace, Matrix.mul_apply, Complex.sq_norm, Complex.normSq_apply,
    Complex.re_sum, Matrix.conjTranspose_apply]

/-- A matrix identity, independent of normalization or positivity. -/
theorem branch_energy (K : A → Matrix O I ℂ) (B : Matrix I L ℂ) (C : Matrix R O ℂ) :
    (∑ z, ‖amplitudes K B C z‖ ^ 2) = effectProbability K (B * Bᴴ) (Cᴴ * C) := by
  simp only [amplitudes, Fintype.sum_prod_type, row_energy, effectProbability, krausReport,
    Matrix.mul_sum, trace_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_assoc Cᴴ C, trace_mul_comm Cᴴ]
  simp only [conjTranspose_mul, Matrix.mul_assoc]

private theorem factor {X : Matrix I I ℂ} (hx : X.PosSemidef) :
    ∃ B : Matrix I I ℂ, X = Bᴴ * B := by
  classical
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hx)

theorem preparation {ρ : Matrix I I ℂ} (hρ : IsDensity ρ) :
    ∃ B : Matrix I I ℂ, B * Bᴴ = ρ := by
  obtain ⟨X,hX⟩ := factor hρ.1
  exact ⟨Xᴴ, by rw [conjTranspose_conjTranspose,hX]⟩

variable [DecidableEq I] [DecidableEq O]

theorem selectors {F : Matrix O O ℂ} (hf : IsBinaryEffect F) :
    ∃ C D : Matrix O O ℂ, Cᴴ * C = F ∧ Dᴴ * D = 1 - F := by
  obtain ⟨C,hC⟩ := factor hf.1
  obtain ⟨D,hD⟩ := factor hf.2
  exact ⟨C,D,hC.symm,hD.symm⟩

variable {K : A → Matrix O I ℂ} {ρ : Matrix I I ℂ} {F : Matrix O O ℂ}

/-- The decision probability follows from the branch reading under
the finite matrix model, for arbitrary rectangular factors. -/
theorem read_eq_effect {read : (A × R × L → ℂ) → ℝ} (h : ReadLaw read)
    (hk : KrausTracePreserving K) (hρ : IsDensity ρ) (hf : IsBinaryEffect F)
    {B : Matrix I L ℂ} {C : Matrix R O ℂ} (hb : B * Bᴴ = ρ) (hc : Cᴴ * C = F) :
    read (amplitudes K B C) = effectProbability K ρ F := by
  have he := branch_energy K B C
  rw [hb,hc] at he
  exact (h.born _ (he.le.trans (effectProbability_bounds K hk hρ hf).2)).trans he


omit [DecidableEq I] in
theorem density_of_preparation (B : Matrix I L ℂ)
    (hb : (∑ i, ∑ k, ‖B i k‖ ^ 2) = 1) : IsDensity (B * Bᴴ) := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose B
  rw [row_energy] at hb
  exact ⟨hp, Complex.ext hb (by simpa using (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm)⟩

omit [DecidableEq I] in
theorem density_iff_amplitudes :
    IsDensity ρ ↔ ∃ B : Matrix I I ℂ, (∑ i, ∑ k, ‖B i k‖ ^ 2) = 1 ∧ B * Bᴴ = ρ := by
  constructor
  · intro hρ
    obtain ⟨B,hb⟩ := preparation hρ
    exact ⟨B,by rw [row_energy,hb,hρ.2,Complex.one_re],hb⟩
  · rintro ⟨B,hb,rfl⟩
    exact density_of_preparation B hb

theorem effect_of_selectors (C D : Matrix R O ℂ) (he : Cᴴ * C + Dᴴ * D = 1) :
    IsBinaryEffect (Cᴴ * C) := by
  refine ⟨Matrix.posSemidef_conjTranspose_mul_self C,?_⟩
  rw [← he, add_sub_cancel_left]
  exact Matrix.posSemidef_conjTranspose_mul_self D

theorem effect_iff_selectors :
    IsBinaryEffect F ↔ ∃ C D : Matrix O O ℂ, Cᴴ * C + Dᴴ * D = 1 ∧ Cᴴ * C = F := by
  constructor
  · intro hf
    obtain ⟨C,D,hc,hd⟩ := selectors hf
    exact ⟨C,D,by rw [hc,hd, add_comm,sub_add_cancel],hc⟩
  · rintro ⟨C,D,he,rfl⟩
    exact effect_of_selectors C D he


/-- Starting directly with normalized amplitudes and a complete pair
of selectors, the branch readings are probabilities summing to one.
The first is the real trace of the effect against the output state. -/
theorem binary_probabilities {read : (A × R × L → ℂ) → ℝ} (h : ReadLaw read)
    (hk : KrausTracePreserving K) (B : Matrix I L ℂ)
    (hb : (∑ i, ∑ k, ‖B i k‖ ^ 2) = 1) (C D : Matrix R O ℂ)
    (he : Cᴴ * C + Dᴴ * D = 1) :
    read (amplitudes K B C) = ((Cᴴ * C) * krausReport K (B * Bᴴ)).trace.re ∧
    read (amplitudes K B C) ∈ Set.Icc (0 : ℝ) 1 ∧
    read (amplitudes K B C) + read (amplitudes K B D) = 1 := by
  have hρ := density_of_preparation B hb
  have hf := effect_of_selectors C D he
  have hc := read_eq_effect h hk hρ hf (B := B) (C := C) rfl rfl
  have hd := read_eq_effect h hk hρ (effect_of_selectors D C ((add_comm _ _).trans he))
    (B := B) (C := D) rfl rfl
  refine ⟨hc,by rw [hc]; exact effectProbability_bounds K hk hρ hf,?_⟩
  rw [hc,hd,show Dᴴ * D = 1 - Cᴴ * C from by rw [← he,add_sub_cancel_left],
    effectProbability_complement K hk hρ.2]
  ring

end
end RecognitionPhysics.Derivation.Quantum.BornBridge
