import RecognitionPhysics.Consciousness.PerfectEffectRecovery

namespace RecognitionPhysics.Consciousness.FiniteDecisionFamily

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.PerfectEffectRecovery
open scoped BigOperators ComplexOrder

noncomputable section

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O]

theorem perfectlyDistinguished_swap
    (K : A → Matrix O I ℂ) (htp : KrausTracePreserving K)
    (ρ σ : Matrix I I ℂ) (hρ : ρ.trace = 1) (hσ : σ.trace = 1)
    (h : PerfectlyDistinguished K ρ σ) : PerfectlyDistinguished K σ ρ := by
  obtain ⟨F, hF, hFc, hp, hm⟩ := h
  refine ⟨1 - F, hFc, ?_, ?_, ?_⟩
  · simpa only [sub_sub_cancel] using hF
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      krausReport_trace K htp σ, hσ, hm, sub_zero]
  · exact perfect_probability_complement_zero K htp F ρ hρ hp

theorem plusState_swap (j k : I) : plusState j k = plusState k j := by
  simp only [plusState, add_comm]

theorem pureMatrix_neg (v : I → ℂ) : pureMatrix (-v) = pureMatrix v := by
  ext i j
  simp [pureMatrix, Matrix.vecMulVec]

theorem minusState_swap (j k : I) : minusState j k = minusState k j := by
  unfold minusState
  rw [show basisVector k - basisVector j = -(basisVector j - basisVector k) by abel]
  rw [pureMatrix_neg]

def UnorderedBinaryGuesses [LinearOrder I] (K : A → Matrix O I ℂ) : Prop :=
  ∀ j k, j < k → PerfectlyDistinguished K (basisState j) (basisState k) ∧
    PerfectlyDistinguished K (plusState j k) (minusState j k)

theorem unordered_binary_guesses_suffice [LinearOrder I]
    (K : A → Matrix O I ℂ) (htp : KrausTracePreserving K)
    (h : UnorderedBinaryGuesses K) : FiniteBinaryGuesses K := by
  have hall : ∀ j k, j ≠ k →
      PerfectlyDistinguished K (basisState j) (basisState k) ∧
      PerfectlyDistinguished K (plusState j k) (minusState j k) := by
    intro j k hne
    rcases lt_or_gt_of_ne hne with hjk | hkj
    · exact h j k hjk
    · obtain ⟨hb, hs⟩ := h k j hkj
      refine ⟨perfectlyDistinguished_swap K htp _ _ (basisState_trace k)
        (basisState_trace j) hb, ?_⟩
      simpa only [plusState_swap k j, minusState_swap k j] using hs
  exact ⟨fun j k hne => (hall j k hne).1, fun j k hne => (hall j k hne).2⟩

end
end RecognitionPhysics.Consciousness.FiniteDecisionFamily
