import RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples

open RecognitionPhysics.Consciousness
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open scoped BigOperators Matrix

namespace RecognitionPhysics.Derivation.Quantum.SharpDephasing

open scoped ComplexOrder

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I]

def dephase (P : Matrix I I ℂ) (b : Bool) : Matrix I I ℂ :=
  if b then P else 1 - P

theorem complement_square {P : Matrix I I ℂ} (hp : P * P = P) :
    (1 - P) * (1 - P) = 1 - P := by
  rw [sub_mul, one_mul, mul_sub, mul_one, hp, sub_self, sub_zero]

theorem dephase_preserving {P : Matrix I I ℂ} (hP : P.IsHermitian) (hp : P * P = P) :
    KrausTracePreserving (dephase P) := by
  simp [KrausTracePreserving, dephase, hP.eq, hp, complement_square hp]

theorem dephase_report {P : Matrix I I ℂ} (hP : P.IsHermitian) (M : Matrix I I ℂ) :
    krausReport (dephase P) M = P * M * P + (1 - P) * M * (1 - P) := by
  simp [krausReport, dephase, hP.eq]

theorem dephase_fixes {P : Matrix I I ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    {M : Matrix I I ℂ} (h : P * M = M * P) : krausReport (dephase P) M = M := by
  have hc : (1 - P) * M = M * (1 - P) := by rw [sub_mul, mul_sub, one_mul, mul_one, h]
  rw [dephase_report hP, h, hc, mul_assoc, mul_assoc, hp, complement_square hp,
    ← mul_add, add_comm P, sub_add_cancel, mul_one]

/-- Neither test state changes when its decision commutes with the projection.
The original positive spectral projection still reads out the answer. -/
theorem dephase_perfect {P : Matrix I I ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    (S : J → Matrix I I ℂ) (hs : ∀ j, (S j).IsHermitian) (hss : ∀ j, S j * S j = 1)
    (hn : ∀ j, positiveProjection (S j) ≠ 0) (hc : ∀ j, P * S j = S j * P) :
    PerfectSharpDecisions (dephase P) S := by
  intro j
  have h₁ := positiveProjection_hermitian (hs j)
  have h₂ := negativeProjection_hermitian (hs j)
  have h₃ := positiveProjection_idempotent (hss j)
  have h₄ := negativeProjection_idempotent (hss j)
  have hm : 1 - positiveProjection (S j) = negativeProjection (S j) :=
    sub_eq_of_eq_add (by rw [add_comm, projections_add])
  refine ⟨positiveProjection (S j), projection_posSemidef h₁ h₃, ?_, ?_, ?_⟩
  · rw [hm]
    exact projection_posSemidef h₂ h₄
  · have hh : P * projectorState (positiveProjection (S j)) =
        projectorState (positiveProjection (S j)) * P := by
      simp only [projectorState, positiveProjection, Matrix.mul_smul, Matrix.smul_mul,
        mul_add, add_mul, mul_one, one_mul, hc]
    rw [dephase_fixes hP hp hh]
    have hz := projectorState_trace h₁ h₃ (hn j)
    simpa only [projectorState, Matrix.mul_smul, h₃] using hz
  · have hh : P * projectorState (negativeProjection (S j)) =
        projectorState (negativeProjection (S j)) * P := by
      simp only [projectorState, negativeProjection, Matrix.mul_smul, Matrix.smul_mul,
        mul_sub, sub_mul, mul_one, one_mul, hc]
    have hz : positiveProjection (S j) * negativeProjection (S j) = 0 := by
      rw [← hm, mul_sub, mul_one, h₃, sub_self]
    rw [dephase_fixes hP hp hh, projectorState, Matrix.mul_smul, hz, smul_zero, Matrix.trace_zero]

omit [DecidableEq I] in
theorem entry_ne_zero {P : Matrix I I ℂ} (h : P ≠ 0) : ∃ i j, P i j ≠ 0 := by
  by_contra! hf
  exact h (Matrix.ext hf)

theorem nonzero_cross_block {P Q : Matrix I I ℂ} (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∃ M : Matrix I I ℂ, P * M * Q ≠ 0 := by
  obtain ⟨i, j, hij⟩ := entry_ne_zero hp
  obtain ⟨k, l, hkl⟩ := entry_ne_zero hq
  let E : Matrix I I ℂ := Matrix.of fun a b => if b = k then (if a = j then 1 else 0) else 0
  refine ⟨E, ?_⟩
  intro h
  have he := congrArg (fun A : Matrix I I ℂ => A i l) h
  have entry (x : I) :
      (P * E) i x = if x = k then P i j else 0 := by
    by_cases h : x = k
    · subst x
      simp [E, Matrix.mul_apply, mul_ite]
    · simp [Matrix.mul_apply, E, h]
  change (P * E * Q) i l = 0 at he
  rw [Matrix.mul_apply] at he
  simp only [entry, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
  exact mul_ne_zero hij hkl he

/-- A nontrivial projection erases a nonzero block, so the channel has no
left inverse even before one asks for recovery on a reference system. -/
theorem dephase_irreversible {P : Matrix I I ℂ} (hP : P.IsHermitian)
    (hp : P * P = P) (h₀ : P ≠ 0) (h₁ : P ≠ 1) : ¬ FullRecoveryTarget (dephase P) := by
  obtain ⟨M, hM⟩ := nonzero_cross_block h₀ (sub_ne_zero.mpr (Ne.symm h₁))
  have hleft : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hz : krausReport (dephase P) (P * M * (1 - P)) = 0 := by
    rw [dephase_report hP]
    have h₁ : P * (P * M * (1 - P)) * P = 0 := by
      rw [mul_assoc, mul_assoc (P * M), hleft, mul_zero, mul_zero]
    have h₂ : (1 - P) * (P * M * (1 - P)) = 0 := by
      rw [← mul_assoc, ← mul_assoc, hleft, zero_mul, zero_mul]
    rw [h₁, h₂, zero_mul, zero_add]
  rintro ⟨n, R, _, hi, _⟩
  apply hM
  rw [← hi (P * M * (1 - P)), hz]
  simp [krausReport]

end
end RecognitionPhysics.Derivation.Quantum.SharpDephasing
