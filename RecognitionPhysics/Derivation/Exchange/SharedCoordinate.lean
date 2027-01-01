import RecognitionPhysics.Derivation.Exchange.UnitaryEvents

/-!
# A common degree of freedom can change the answer

Two events with disjoint participants act on one and the same complex
pair. The two possible orders have identical local reports but send
the same input to nonzero orthogonal outputs. Unitarity alone does
not imply the independence of disjoint events.
-/

namespace RecognitionPhysics.Derivation.Exchange.SharedCoordinate

open Matrix RecognitionPhysics.Exchange.Histories EventEvolution UnitaryEvents
noncomputable section

abbrev E := Event (Fin 4) Bool
def first : E := ⟨0, 1, by decide, true⟩
def second : E := ⟨2, 3, by decide, false⟩

def exchange : Gate := by
  refine ⟨!![0, 1; 1, 0], mem_unitaryGroup_iff.mpr ?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

def phase : Gate := by
  refine ⟨!![1, 0; 0, Complex.I], mem_unitaryGroup_iff.mpr ?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

def shared (e : E) : ℂ × ℂ → ℂ × ℂ :=
  step (if e.data then exchange else phase).val

theorem locally_equal (a : Fin 4) :
    localHistory a [first, second] = localHistory a [second, first] := by
  fin_cases a <;> rfl

theorem forward :
    evolve shared [first, second] (1, 1) = (1, Complex.I) := by
  simp [evolve, shared, first, second, exchange, phase, step, mulVec, dotProduct, Fin.sum_univ_two]

theorem backward :
    evolve shared [second, first] (1, 1) = (Complex.I, 1) := by
  simp [evolve, shared, first, second, exchange, phase, step, mulVec, dotProduct, Fin.sum_univ_two]

theorem orthogonal :
    let v := evolve shared [first, second] (1, 1)
    let w := evolve shared [second, first] (1, 1)
    v ≠ 0 ∧ w ≠ 0 ∧ star v.1 * w.1 + star v.2 * w.2 = 0 := by
  simp [forward, backward, Prod.mk_eq_zero]

theorem not_independent : ¬ Independent shared := by
  intro h
  have hz := (local_order_iff shared).mpr h _ _ locally_equal (1, 1)
  rw [forward, backward] at hz
  have h1 : Complex.I = 1 := congrArg Prod.snd hz
  have hr := congrArg Complex.re h1
  simp at hr

end
end RecognitionPhysics.Derivation.Exchange.SharedCoordinate
