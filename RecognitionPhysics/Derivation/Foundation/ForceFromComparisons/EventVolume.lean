import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

def tickParity : (Fin 4 → ℤ) →+ ZMod 2 :=
  AddMonoidHom.mk' (fun n => ((∑ a, n a : ℤ) : ZMod 2)) (by
    intro x y
    simp [Finset.sum_add_distrib])

def evenTickRecords : AddSubgroup (Fin 4 → ℤ) := tickParity.ker

theorem tickParity_surjective : Function.Surjective tickParity := by
  intro z
  fin_cases z
  · exact ⟨0, by simp [tickParity]⟩
  · refine ⟨![1, 0, 0, 0], ?_⟩
    simp [tickParity, Fin.sum_univ_four]

theorem the_events_have_index_two : evenTickRecords.index = 2 := by
  unfold evenTickRecords
  rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.mpr tickParity_surjective, AddSubgroup.card_top, Nat.card_zmod]

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
