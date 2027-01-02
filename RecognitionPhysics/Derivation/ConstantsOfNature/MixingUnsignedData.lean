import RecognitionPhysics.Derivation.ConstantsOfNature.MixingDataTests

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

def withJ (r : Reading) (a : ℝ) : Reading := {r with j := a}

/-- The last coordinate of r is ignored. -/
def ModulusFit (r : Reading) (m : Mixing) : Prop := ∃ a, Matches (withJ r a) m

theorem completion_test (r : Reading) (a : ℝ) :
    Feasible (withJ r a) ↔
      (Bounds r ∧ horizontal r ^ 2 + (2 * (1-r.e3) * a)^2 = 4 * product r) ∨
      (Edge (withJ r 0) ∧ a = 0) := by
  unfold Feasible
  refine or_congr Iff.rfl ?_
  simp only [withJ, Edge]
  tauto

theorem modulus_possible (r : Reading) :
    (∃ m, ModulusFit r m) ↔
      (Bounds r ∧ horizontal r ^ 2 ≤ 4 * product r) ∨ Edge (withJ r 0) := by
  unfold ModulusFit
  rw [exists_comm]
  simp only [feasible_iff, completion_test]
  constructor
  · rintro ⟨a, ⟨b,e⟩ | ⟨f,_⟩⟩
    · exact Or.inl ⟨b,le_trans (le_add_of_nonneg_right (sq_nonneg _)) e.le⟩
    · exact Or.inr f
  · rintro (⟨b,e⟩ | f)
    · have p := sub_pos.mpr b.2.1
      have n : 2 * (1 - r.e3) ≠ 0 := by positivity
      refine ⟨√(4 * product r - horizontal r ^ 2) / (2 * (1-r.e3)), Or.inl ⟨b,?_⟩⟩
      rw [mul_div_cancel₀ _ n, sq_sqrt (sub_nonneg.mpr e)]
      ring
    · exact ⟨0, Or.inr ⟨f,rfl⟩⟩

/-- For feasible data the first four numbers leave exactly the two
opposite signed values, which coincide at zero. -/
theorem compatible_signs {r : Reading} (f : Feasible r) (a : ℝ) :
    Feasible (withJ r a) ↔ a = r.j ∨ a = -r.j := by
  rw [completion_test]
  rcases f with ⟨b,e⟩ | g
  · have ne : ¬ Edge (withJ r 0) := fun g => b.2.1.ne g.1
    have p := sub_pos.mpr b.2.1
    have n : (2 * (1 - r.e3))^2 ≠ 0 := by positivity
    unfold Equation vertical at e
    simp only [and_iff_right b, ne, false_and, or_false]
    rw [← e, add_right_inj, mul_pow _ a, mul_pow _ r.j, ← sq_eq_sq_iff_eq_or_eq_neg]
    exact ⟨mul_left_cancel₀ n,congrArg (fun x => (2 * (1 - r.e3))^2 * x)⟩
  · have nb : ¬ Bounds r := fun b => b.2.1.ne g.1
    have e := g.2.2.2.1
    have k : Edge (withJ r 0) := ⟨g.1,g.2.1,g.2.2.1,rfl,g.2.2.2.2⟩
    simp only [nb,false_and,false_or,and_iff_right k,e,neg_zero,or_self]

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
