import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.CompletionConservativity

/-!
# Countably many certificates

Suppose every value in a set has a certificate and each certificate
identifies at most one such value. Choosing a certificate for each
value gives an injection. Countably many certificates of this kind
cannot cover the reals.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace FiniteCertificateTransfer

open CompletionConservativity

structure SoundFaithfulCover {N D Cert : Type} (C : Completion N D Cert) (P : D → Prop) : Prop where
  complete : ∀ d, P d → ∃ c, C.certifies c d
  sound : ∀ c d, C.certifies c d → P d
  faithful : ∀ c d₁ d₂, C.certifies c d₁ → C.certifies c d₂ → d₁ = d₂

theorem everything_certified_not_faithful
    {N D Cert : Type} (C : Completion N D Cert)
    (htriv : ∀ c d, C.certifies c d) (c0 : Cert)
    {d₁ d₂ : D} (hne : d₁ ≠ d₂) :
    ¬ (∀ c d₁ d₂, C.certifies c d₁ → C.certifies c d₂ → d₁ = d₂) :=
  fun hfaith => hne (hfaith c0 d₁ d₂ (htriv c0 d₁) (htriv c0 d₂))

theorem soundFaithfulCover_injects
    {N D Cert : Type} {C : Completion N D Cert} {P : D → Prop}
    (cover : SoundFaithfulCover C P) :
    ∃ f : {d // P d} → Cert, Function.Injective f := by
  classical
  refine ⟨fun w => Classical.choose (cover.complete w.1 w.2), ?_⟩
  intro w₁ w₂ hfeq
  have h1 : C.certifies (Classical.choose (cover.complete w₁.1 w₁.2)) w₁.1 :=
    Classical.choose_spec (cover.complete w₁.1 w₁.2)
  have h2 : C.certifies (Classical.choose (cover.complete w₂.1 w₂.2)) w₂.1 :=
    Classical.choose_spec (cover.complete w₂.1 w₂.2)
  have hc : Classical.choose (cover.complete w₁.1 w₁.2)
            = Classical.choose (cover.complete w₂.1 w₂.2) := hfeq
  rw [hc] at h1
  exact Subtype.ext (cover.faithful _ _ _ h1 h2)

theorem soundFaithfulCover_countable_witnesses
    {N D Cert : Type} [Countable Cert] {C : Completion N D Cert} {P : D → Prop}
    (cover : SoundFaithfulCover C P) :
    Countable {d // P d} := by
  obtain ⟨f, hf⟩ := soundFaithfulCover_injects cover
  rw [← Cardinal.mk_le_aleph0_iff]
  exact le_trans (Cardinal.mk_le_of_injective hf) Cardinal.mk_le_aleph0

theorem no_soundFaithfulCover_of_uncountable_witnesses
    {N D Cert : Type} [Countable Cert] {C : Completion N D Cert} {P : D → Prop}
    (hunc : ¬ Countable {d // P d}) (cover : SoundFaithfulCover C P) : False :=
  hunc (soundFaithfulCover_countable_witnesses cover)

theorem reals_uncountable_witnesses : ¬ Countable {_x : ℝ // True} := by
  intro h
  haveI := h
  have hinj : Function.Injective (fun x : ℝ => (⟨x, trivial⟩ : {_x : ℝ // True})) :=
    fun a b hab => congrArg Subtype.val hab
  have hRcount : Countable ℝ := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact le_trans (Cardinal.mk_le_of_injective hinj) Cardinal.mk_le_aleph0
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_real] at hRcount
  exact (not_le.mpr Cardinal.aleph0_lt_continuum) hRcount

theorem no_sound_faithful_certification_of_reals
    {N Cert : Type} [Countable Cert] (C : Completion N ℝ Cert)
    (cover : SoundFaithfulCover C (fun _ : ℝ => True)) : False :=
  no_soundFaithfulCover_of_uncountable_witnesses reals_uncountable_witnesses cover

end FiniteCertificateTransfer
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
