import Mathlib.Logic.Basic

namespace RecognitionPhysics.Derivation.PRCGrow.DeltaForcedNoEnumeration

theorem no_enumeration_seq : ¬ ∃ f : ℕ → (ℕ → Bool), Function.Surjective f := by
  rintro ⟨f, hf⟩
  obtain ⟨n, hn⟩ := hf (fun k => !(f k k))
  have := congrFun hn n
  simp at this

end RecognitionPhysics.Derivation.PRCGrow.DeltaForcedNoEnumeration
