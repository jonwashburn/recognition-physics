import RecognitionPhysics.Derivation.Quantum.SharpGramDecoder

/-! # Sharp branches with arbitrary finite Kraus selectors -/

namespace RecognitionPhysics.Derivation.Quantum.SectorRecovery

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCoherence ErasedDecision SharpDephasing SharpUpdate SharpRate UnitaryStep Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {I O A B C : Type} [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C]


def after (R : B → Matrix I O ℂ) (K : A → Matrix O C ℂ) (t : B × A) :=
  R t.1 * K t.2

omit [Fintype I] in
theorem after_report (R : B → Matrix I O ℂ) (K : A → Matrix O C ℂ) (X : Matrix C C ℂ) :
    krausReport (after R K) X = krausReport R (krausReport K X) := by
  simp only [krausReport,after,Fintype.sum_prod_type,Matrix.mul_sum,Matrix.sum_mul,
    conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype A] [Fintype C] in
theorem after_gram (R : B → Matrix I O ℂ) (K : A → Matrix O C ℂ) (i j : A) :
    ∑ b, (after R K (b,i))ᴴ * after R K (b,j) =
      (K i)ᴴ * (∑ b, (R b)ᴴ * R b) * K j := by
  simp only [after,conjTranspose_mul,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]

omit [Fintype C] in
theorem after_sum (R : B → Matrix I O ℂ) (K : A → Matrix O C ℂ) :
    ∑ t, (after R K t)ᴴ * after R K t =
      ∑ i, (K i)ᴴ * (∑ b, (R b)ᴴ * R b) * K i := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => after_gram R K i i

omit [Fintype C] in
theorem after_tp [DecidableEq O] [DecidableEq C] {R : B → Matrix I O ℂ} {K : A → Matrix O C ℂ}
    (hr : KrausTracePreserving R) (hk : KrausTracePreserving K) :
    KrausTracePreserving (after R K) := by
  unfold KrausTracePreserving at *
  rw [after_sum,hr]
  simpa only [Matrix.mul_one] using hk

variable [DecidableEq I] [DecidableEq O]
  {P : Matrix I I ℂ} {K : A → Matrix O I ℂ} {E : B → Matrix I O ℂ} {F : C → Matrix I O ℂ}

def Branches (P : Matrix I I ℂ) (K : A → Matrix O I ℂ)
    (E : B → Matrix I O ℂ) (F : C → Matrix I O ℂ) : Prop :=
  (∑ b, (E b)ᴴ * E b) + (∑ c, (F c)ᴴ * F c) = 1 ∧
    Corner (after E K) P ∧ Corner (after F K) (1-P)

def SectorGram (P : Matrix I I ℂ) (K : A → Matrix O I ℂ) : Prop :=
  ∀ i j, ∃ a b : ℂ, (K i)ᴴ * K j = a • P + b • (1-P)

theorem branches_iff (hP : P.IsHermitian) (hp : P * P = P) :
    Branches P K E F ↔ (∑ b, (E b)ᴴ * E b) + (∑ c, (F c)ᴴ * F c) = 1 ∧
      Silent (after E K) (1-P) ∧ Silent (after F K) P ∧
      Undisturbed P (after E K) (after F K) := by
  rw [characterization hP hp]
  rfl

theorem branches_tp (hp : P * P = P) (h : Branches P K E F) : KrausTracePreserving K := by
  have ht := trace_preserving h.2.1 h.2.2 hp
  rw [KrausTracePreserving,Fintype.sum_sum_type] at ht
  change (∑ j, (after E K j)ᴴ * after E K j) + (∑ j, (after F K j)ᴴ * after F K j) = 1 at ht
  rw [after_sum,after_sum,← Finset.sum_add_distrib] at ht
  simpa only [← Matrix.add_mul,← Matrix.mul_add,h.1,Matrix.mul_one] using ht

omit [DecidableEq O] [DecidableEq I] in
theorem corner_gram (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0)
    (h : Corner (after E K) P) (i j : A) :
    ∃ a : ℂ, (K i)ᴴ * (∑ b, (E b)ᴴ * E b) * K j = a • P := by
  obtain ⟨a,_,ha⟩ := corner_coefficients hP hn h
  refine ⟨∑ b, star (a (b,i)) * a (b,j),?_⟩
  rw [← after_gram]
  simp only [ha,conjTranspose_smul,hP.eq,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
    hp,Finset.sum_smul,mul_comm]

theorem branches_gram (hP : P.IsHermitian) (hp : P * P = P)
    (hn : P ≠ 0) (ho : P ≠ 1) (h : Branches P K E F) : SectorGram P K := by
  intro i j
  obtain ⟨a,ha⟩ := corner_gram hP hp hn h.2.1 i j
  obtain ⟨b,hb⟩ := corner_gram (isHermitian_one.sub hP) (complement_square hp)
    (sub_ne_zero.mpr ho.symm) h.2.2 i j
  refine ⟨a,b,?_⟩
  rw [← ha,← hb,← Matrix.add_mul,← Matrix.mul_add,h.1,Matrix.mul_one]

end
end RecognitionPhysics.Derivation.Quantum.SectorRecovery
