import RecognitionPhysics.Ethics.DecisionRecoveryAlgebra

namespace RecognitionPhysics.Consciousness.KrausScalarGramRecovery

open RecognitionPhysics.Ethics.DecisionRecoveryAlgebra
open scoped BigOperators

noncomputable section

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]
  [DecidableEq I] [DecidableEq O]

def krausReport (K : A → Matrix O I ℂ) (ρ : Matrix I I ℂ) : Matrix O O ℂ :=
  ∑ b : A, K b * ρ * (K b).conjTranspose

def sandwichCoefficient (α : A → A → ℂ) (a : A) : ℂ :=
  ∑ b : A, α a b * α b a

theorem sandwich_report
    (K : A → Matrix O I ℂ) (α : A → A → ℂ)
    (hgram : ∀ a b, (K a).conjTranspose * K b =
      α a b • (1 : Matrix I I ℂ))
    (a : A) (ρ : Matrix I I ℂ) :
    (K a).conjTranspose * krausReport K ρ * K a =
      sandwichCoefficient α a • ρ := by
  rw [krausReport, Matrix.mul_sum, Matrix.sum_mul]
  rw [sandwichCoefficient, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (K a).conjTranspose * (K b * ρ * (K b).conjTranspose) * K a =
        ((K a).conjTranspose * K b) * ρ *
          ((K b).conjTranspose * K a) := by
            simp only [Matrix.mul_assoc]
    _ = (α a b • (1 : Matrix I I ℂ)) * ρ *
          (α b a • (1 : Matrix I I ℂ)) := by
            rw [hgram a b, hgram b a]
    _ = (α a b * α b a) • ρ := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      rw [mul_comm (α b a) (α a b)]

def extractedRecovery (K : A → Matrix O I ℂ)
    (α : A → A → ℂ) (a : A) (X : Matrix O O ℂ) : Matrix I I ℂ :=
  (sandwichCoefficient α a)⁻¹ •
    ((K a).conjTranspose * X * K a)

theorem extractedRecovery_leftInverse
    (K : A → Matrix O I ℂ) (α : A → A → ℂ)
    (hgram : ∀ a b, (K a).conjTranspose * K b =
      α a b • (1 : Matrix I I ℂ))
    (a : A) (ha : sandwichCoefficient α a ≠ 0) :
    Function.LeftInverse (extractedRecovery K α a) (krausReport K) := by
  intro ρ
  rw [extractedRecovery, sandwich_report K α hgram a ρ, smul_smul]
  exact (inv_mul_cancel₀ ha).symm ▸ one_smul ℂ ρ

theorem binary_decisions_supply_extracted_recovery
    (K : A → Matrix O I ℂ) (base : I)
    (basis : ∀ a b j k, j ≠ k → columnInner (K a) (K b) j k = 0)
    (superposition : ∀ a b j k, j ≠ k →
      sumDifferenceInner (K a) (K b) j k = 0)
    (a : A)
    (ha : sandwichCoefficient
      (fun b c => columnInner (K b) (K c) base base) a ≠ 0) :
    Function.LeftInverse
      (extractedRecovery K
        (fun b c => columnInner (K b) (K c) base base) a)
      (krausReport K) := by
  apply extractedRecovery_leftInverse K
    (fun b c => columnInner (K b) (K c) base base)
  · intro b c
    exact kraus_gram_scalar_of_binary_decisions K base basis superposition b c
  · exact ha

theorem krausReport_injective_of_binary_decisions
    (K : A → Matrix O I ℂ) (base : I)
    (basis : ∀ a b j k, j ≠ k → columnInner (K a) (K b) j k = 0)
    (superposition : ∀ a b j k, j ≠ k →
      sumDifferenceInner (K a) (K b) j k = 0)
    (a : A)
    (ha : sandwichCoefficient
      (fun b c => columnInner (K b) (K c) base base) a ≠ 0) :
    Function.Injective (krausReport K) :=
  (binary_decisions_supply_extracted_recovery K base basis superposition a ha).injective

end

end RecognitionPhysics.Consciousness.KrausScalarGramRecovery
