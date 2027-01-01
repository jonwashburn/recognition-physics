import Mathlib

/-!
# Mode indices modulo eight

The mode index in Fin 8 maps to its residue in ZMod 8. The map
preserves modular addition. This construction concerns the grading
indices. It does not classify Clifford algebras or spin groups.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace CliffordBridge

noncomputable def euclideanQuadraticForm3 : QuadraticForm ℝ (Fin 3 → ℝ) :=

  QuadraticMap.sq.comp (LinearMap.proj 0) +
  QuadraticMap.sq.comp (LinearMap.proj 1) +
  QuadraticMap.sq.comp (LinearMap.proj 2)

noncomputable def euclideanQuadraticForm8 : QuadraticForm ℝ (Fin 8 → ℝ) :=
  Finset.univ.sum fun i => QuadraticMap.sq.comp (LinearMap.proj i)

abbrev Cl3 := CliffordAlgebra euclideanQuadraticForm3

abbrev Cl8 := CliffordAlgebra euclideanQuadraticForm8

abbrev GradingGroup := ZMod 8

def modeToGrading (k : Fin 8) : GradingGroup := k.val

theorem grading_add_compatible (k k' : Fin 8) :
    modeToGrading ⟨(k.val + k'.val) % 8, Nat.mod_lt _ (by norm_num)⟩ =
    modeToGrading k + modeToGrading k' := by
  simp only [modeToGrading]

  simp only [ZMod.natCast_mod, Nat.cast_add]

structure DFTCliffordBridge where

  mode_grade_correspondence : Fin 8 → GradingGroup

  preserves_addition : ∀ k k' : Fin 8,
    mode_grade_correspondence ⟨(k.val + k'.val) % 8, Nat.mod_lt _ (by norm_num)⟩ =
    mode_grade_correspondence k + mode_grade_correspondence k'

  eigenvalue_has_period_eight : ∀ k : Fin 8, mode_grade_correspondence k + 8 = mode_grade_correspondence k

def canonicalBridge : DFTCliffordBridge := {
  mode_grade_correspondence := modeToGrading
  preserves_addition := grading_add_compatible
  eigenvalue_has_period_eight := fun k => by
    have h8 : (8 : GradingGroup) = 0 := by decide
    simp [modeToGrading, h8]
}

end CliffordBridge
end Foundation
end RecognitionPhysics.Derivation
