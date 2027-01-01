import Mathlib

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace RealLineNonNativity

def Faithful {D Cert : Type} (assign : D → Cert) : Prop :=
  Function.Injective assign

theorem faithful_cover_into_countable_imp_countable
    {W Cert : Type} [Countable Cert] (assign : W → Cert) (h : Faithful assign) :
    Countable W := by
  have hinj : Function.Injective assign := h
  rw [← Cardinal.mk_le_aleph0_iff]
  have h1 : Cardinal.mk W ≤ Cardinal.mk Cert := Cardinal.mk_le_of_injective hinj
  have h2 : Cardinal.mk Cert ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  exact le_trans h1 h2

theorem no_faithful_cover_of_uncountable
    {D Cert : Type} [Countable Cert] (hD : ¬ Countable D) (assign : D → Cert) :
    ¬ Faithful assign :=
  fun hinj => hD (faithful_cover_into_countable_imp_countable assign hinj)

theorem real_uncountable : ¬ Countable ℝ := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_real]
  exact not_le.mpr Cardinal.aleph0_lt_continuum

theorem real_not_faithfully_certifiable
    {Cert : Type} [Countable Cert] (assign : ℝ → Cert) :
    ¬ Faithful assign :=
  no_faithful_cover_of_uncountable real_uncountable assign

theorem countable_witness_has_faithful_cover
    {W : Type} [Countable W] : ∃ assign : W → ℕ, Faithful assign := by
  obtain ⟨f, hf⟩ := exists_injective_nat W
  exact ⟨f, hf⟩

theorem faithful_cover_into_countable_iff_countable
    {W : Type} :
    (∃ assign : W → ℕ, Faithful assign) ↔ Countable W := by
  constructor
  · rintro ⟨assign, h⟩
    exact faithful_cover_into_countable_imp_countable assign h
  · intro hW
    exact countable_witness_has_faithful_cover

end RealLineNonNativity
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
