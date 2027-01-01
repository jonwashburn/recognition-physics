import RecognitionPhysics.Consciousness.KrausScalarGramRecovery

namespace RecognitionPhysics.Consciousness.FiniteDecisionRecovery

open RecognitionPhysics.Ethics.DecisionRecoveryAlgebra
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open scoped BigOperators ComplexOrder

noncomputable section

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O]

def KrausTracePreserving (K : A → Matrix O I ℂ) : Prop :=
  ∑ a, (K a).conjTranspose * K a = 1

def scalarGram (K : A → Matrix O I ℂ) (base : I) : Matrix A A ℂ :=
  fun a b => columnInner (K a) (K b) base base

theorem scalarGram_posSemidef (K : A → Matrix O I ℂ) (base : I) :
    (scalarGram K base).PosSemidef := by
  exact Matrix.posSemidef_conjTranspose_mul_self (fun r a => K a r base)

theorem scalarGram_trace_one (K : A → Matrix O I ℂ) (base : I)
    (htp : KrausTracePreserving K) : (scalarGram K base).trace = 1 := by
  have h := congrArg (fun M : Matrix I I ℂ => M base base) htp
  simpa [KrausTracePreserving, scalarGram, Matrix.trace, Matrix.diag,
    columnInner_eq_gram, Matrix.sum_apply] using h

theorem exists_nonzero_diagonal (K : A → Matrix O I ℂ) (base : I)
    (htp : KrausTracePreserving K) : ∃ a, scalarGram K base a a ≠ 0 := by
  by_contra h
  push_neg at h
  have hz : (scalarGram K base).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, h]
  have := scalarGram_trace_one K base htp
  exact zero_ne_one (hz.symm.trans this)

theorem sandwichCoefficient_nonzero_of_diagonal
    (α : Matrix A A ℂ) (hα : α.IsHermitian) (a : A)
    (ha : α a a ≠ 0) : sandwichCoefficient α a ≠ 0 := by
  intro hz
  have hd : star (fun b => α b a) ⬝ᵥ (fun b => α b a) = 0 := by
    simpa only [sandwichCoefficient, dotProduct, Pi.star_apply,
      hα.apply] using hz
  have hv : (fun b => α b a) = 0 := dotProduct_star_self_eq_zero.mp hd
  exact ha (congrFun hv a)

theorem exists_nonzero_sandwich (K : A → Matrix O I ℂ) (base : I)
    (htp : KrausTracePreserving K) :
    ∃ a, sandwichCoefficient (scalarGram K base) a ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_nonzero_diagonal K base htp
  exact ⟨a, sandwichCoefficient_nonzero_of_diagonal _
    (scalarGram_posSemidef K base).isHermitian a ha⟩

theorem trace_preserving_binary_decisions_supply_leftInverse
    (K : A → Matrix O I ℂ) (base : I) (htp : KrausTracePreserving K)
    (basis : ∀ a b j k, j ≠ k → columnInner (K a) (K b) j k = 0)
    (superposition : ∀ a b j k, j ≠ k →
      sumDifferenceInner (K a) (K b) j k = 0) :
    ∃ a, Function.LeftInverse (extractedRecovery K (scalarGram K base) a)
      (krausReport K) := by
  obtain ⟨a, ha⟩ := exists_nonzero_sandwich K base htp
  exact ⟨a, binary_decisions_supply_extracted_recovery K base basis superposition a ha⟩

def referenceKraus (K : A → Matrix O I ℂ) (d : ℕ) :
    A → Matrix (O × Fin d) (I × Fin d) ℂ :=
  fun a => Matrix.kronecker (K a) (1 : Matrix (Fin d) (Fin d) ℂ)

def FullRecoveryTarget (K : A → Matrix O I ℂ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → Matrix I O ℂ), KrausTracePreserving R ∧
    (∀ X, krausReport R (krausReport K X) = X) ∧
    (∀ d (X : Matrix (I × Fin d) (I × Fin d) ℂ),
      krausReport (referenceKraus R d) (krausReport (referenceKraus K d) X) = X)

end
end RecognitionPhysics.Consciousness.FiniteDecisionRecovery
