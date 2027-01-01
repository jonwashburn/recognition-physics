import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.DimensionTransport

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps

theorem ppt_boundary_iff_two_three : PPTBoundaryTarget ↔ PPTComplete 2 3 := by
  constructor
  · intro h
    exact (h 2 3 (by omega) (by omega)).mpr (by norm_num)
  · intro h d e hd he
    refine ⟨ppt_complete_product_le_six hd he, ?_⟩
    intro hde
    have hd3 : d ≤ 3 := by nlinarith
    have he3 : e ≤ 3 := by nlinarith
    by_cases hd2 : d = 2
    · subst d
      exact h.mono (by omega) (by omega) (by omega) he3
    · have hd' : d = 3 := by omega
      have he' : e = 2 := by nlinarith
      subst d
      subst e
      exact h.swap

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
