import Mathlib
import RecognitionPhysics.Derivation.Foundation.ReadingIsOrthogonal

/-!
# Separating outcomes

The equivalence and counterexample use exactly the operator properties
in the statements. They do not select a specific measurement device.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace RecognitionAct

open scoped BigOperators
open RecognitionPhysics.Derivation.Foundation.ReadingIsOrthogonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma outcome_true_false_mul (A : Module.End ℝ E) :
    outcomePart true A * outcomePart false A = (4:ℝ)⁻¹ • (1 - A * A) := by
  have hkey : (1 + A) * (1 - A) = (1 : Module.End ℝ E) - A * A := by
    noncomm_ring
  simp only [outcomePart, sgnR_true, sgnR_false, one_smul, neg_smul]
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sub_eq_add_neg, hkey]
  norm_num

theorem own_undo_iff_outcomes_separate (A : Module.End ℝ E) :
    A * A = 1 ↔ outcomePart true A * outcomePart false A = 0 := by
  constructor
  · intro h
    rw [outcome_true_false_mul, h, sub_self, smul_zero]
  · intro h
    have h4 : (4:ℝ)⁻¹ ≠ 0 := by norm_num
    have hsub : (1 : Module.End ℝ E) - A * A = 0 := by
      have hsmul : (4:ℝ)⁻¹ • ((1 : Module.End ℝ E) - A * A) = 0 := by
        rw [← outcome_true_false_mul, h]
      exact (smul_eq_zero.mp hsmul).resolve_left h4
    exact (sub_eq_zero.mp hsub).symm

theorem outcomes_cover_the_pass (A : Module.End ℝ E) :
    outcomePart true A + outcomePart false A = 1 :=
  outcomePart_add_eq_one A

def IsRecognitionAct (A : Module.End ℝ E) : Prop :=
  A.IsSymmetric ∧ A * A = 1

theorem recognitionAct_own_undo {A : Module.End ℝ E} (h : IsRecognitionAct A) :
    A * A = 1 :=
  h.2

theorem recognitionAct_outcomes_separate {A : Module.End ℝ E}
    (h : IsRecognitionAct A) :
    outcomePart true A * outcomePart false A = 0 :=
  (own_undo_iff_outcomes_separate A).mp h.2

theorem recognitionAct_symmetric {A : Module.End ℝ E} (h : IsRecognitionAct A) :
    A.IsSymmetric :=
  h.1

theorem id_isSymmetric : (1 : Module.End ℝ E).IsSymmetric := by
  intro x y
  simp

theorem id_mul_self : (1 : Module.End ℝ E) * (1 : Module.End ℝ E) = 1 := by
  simp

theorem identity_is_recognitionAct : IsRecognitionAct (1 : Module.End ℝ E) :=
  ⟨id_isSymmetric, id_mul_self⟩

noncomputable def twiceId : Module.End ℝ (EuclideanSpace ℝ (Fin 2)) :=
  (2:ℝ) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 2)))

theorem twiceId_isSymmetric : twiceId.IsSymmetric := by
  intro x y
  change inner ℝ ((2:ℝ) • x) y = inner ℝ x ((2:ℝ) • y)
  rw [real_inner_smul_left, real_inner_smul_right]

theorem twiceId_sq :
    twiceId * twiceId = (4:ℝ) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) := by
  simp [twiceId]
  module

set_option linter.unnecessarySimpa false in
theorem twiceId_not_own_undo : ¬ twiceId * twiceId = 1 := by
  intro h
  have h4 : (4:ℝ) • (1 : Module.End ℝ (EuclideanSpace ℝ (Fin 2))) = 1 :=
    twiceId_sq.symm.trans h
  let ψ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hfun : (4:ℝ) • ψ = ψ := by
    simpa using LinearMap.congr_fun h4 ψ
  have hc : (4:ℝ) = (1:ℝ) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hfun
    simpa [ψ, EuclideanSpace.single_apply] using this
  norm_num at hc

theorem twiceId_not_recognitionAct : ¬ IsRecognitionAct twiceId := by
  intro h
  exact twiceId_not_own_undo h.2

theorem twiceId_outcomes_overlap :
    outcomePart true twiceId * outcomePart false twiceId ≠ 0 := by
  intro h
  exact twiceId_not_own_undo ((own_undo_iff_outcomes_separate twiceId).mpr h)

end RecognitionAct
end Foundation
end RecognitionPhysics.Derivation
