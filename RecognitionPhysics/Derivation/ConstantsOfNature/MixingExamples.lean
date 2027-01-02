import RecognitionPhysics.Derivation.ConstantsOfNature.MixingSignAmbiguity

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

/-- Synthetic readings, with an arbitrary fifth entry. -/
def symmetric (a : ℝ) : Reading := ⟨1/4,3/8,3/8,5/16,a⟩

theorem two_signs (a : ℝ) :
    Feasible (symmetric a) ↔ a = 3/32 ∨ a = -(3/32) := by
  have f : Feasible (symmetric (3/32)) := by
    norm_num [Feasible, symmetric, Bounds, Set.mem_Icc, Equation, horizontal, vertical,
      offset, product, Edge]
  exact compatible_signs f a

theorem sign_identifies : Identifying (symmetric (3/32)) ∧
    Identifying (symmetric (-(3/32))) ∧ ¬ (∃! m, ModulusFit (symmetric 0) m) := by
  rw [modulus_unique]
  norm_num [Identifying, symmetric, Bounds, Set.mem_Icc, Equation, horizontal, vertical,
    offset, product]

theorem incompatible : ¬ ∃ m, Matches (symmetric 0) m := by
  rw [feasible_iff,two_signs]
  norm_num

theorem flat_family {t : ℝ} (h : Phase t) :
    ∃ m, Matches ⟨0,1/2,1/2,1/4,0⟩ m ∧ m 3 = t := by
  apply singular_phases _ _ h
  · norm_num [Feasible, Bounds, Set.mem_Icc, Equation, horizontal, vertical, offset, product, Edge]
  · norm_num [Identifying, product]

/-- The principal phase restriction matters for literal equality of the real slots. -/
theorem without_phase_branch (x y z t : ℝ) :
    sample (pack x y z t) = sample (pack x y z (t+2*π)) ∧
      pack x y z t ≠ pack x y z (t+2*π) := by
  constructor
  · rw [sample_pack,sample_pack,sin_add_two_pi,cos_add_two_pi]
  · intro h
    have e := congrFun h 3
    change t = t + 2 * π at e
    linarith [pi_pos]

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
