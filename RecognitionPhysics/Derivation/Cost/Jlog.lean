import Mathlib
import Mathlib.Analysis.Complex.Trigonometric
import RecognitionPhysics.Derivation.Cost
import RecognitionPhysics.Derivation.Cost.Convexity

namespace RecognitionPhysics.Derivation
namespace Cost

@[simp] lemma Jlog_as_exp (t : ℝ) :
    Jlog t = ((Real.exp t + Real.exp (-t)) / 2) - 1 := by
  rw [Jlog_as_cosh, Real.cosh_eq]

attribute [simp] Jlog_eq_cosh_sub_one

@[simp] lemma Jlog_pos_iff (t : ℝ) : 0 < Jlog t ↔ t ≠ 0 := by
  rw [Jlog_as_cosh]
  constructor
  · intro ht
    have : (1 : ℝ) < Real.cosh t := (sub_pos).1 ht
    exact (Real.one_lt_cosh (x := t)).1 this
  · intro hne
    have : (1 : ℝ) < Real.cosh t := (Real.one_lt_cosh (x := t)).2 hne
    exact (sub_pos).2 this

theorem Jlog_strictMonoOn_Ici0 : StrictMonoOn Jlog (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  have hcosh : Real.cosh x < Real.cosh y :=
    Real.cosh_strictMonoOn hx hy hxy
  rw [Jlog_as_cosh, Jlog_as_cosh]
  exact sub_lt_sub_right hcosh 1

end Cost
end RecognitionPhysics.Derivation
