import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.U1Normalization
import RecognitionPhysics.Derivation.Constants.AlphaExponentialForm

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace KappaGamma

open RecognitionPhysics.Derivation.Constants.AlphaGenesis.U1Normalization
open RecognitionPhysics.Derivation.Constants.AlphaDerivation

theorem alphaInv_pos : 0 < Constants.alphaInv :=
  AlphaExponentialForm.alphaInv_positive

noncomputable def alphaInvK (κ : ℝ) : ℝ := κ * Constants.alphaInv

@[simp] theorem alphaInvK_one : alphaInvK 1 = Constants.alphaInv := by
  simp [alphaInvK]

theorem alphaInvK_strictMono : StrictMono alphaInvK := by
  intro a b hab
  exact mul_lt_mul_of_pos_right hab alphaInv_pos

theorem alphaInvK_injective : Function.Injective alphaInvK :=
  alphaInvK_strictMono.injective

theorem alphaInvK_pos {κ : ℝ} (hκ : 0 < κ) : 0 < alphaInvK κ :=
  mul_pos hκ alphaInv_pos

def ForcedClosure (_κ : ℝ) : Prop :=
  cube_cycle_rank = 5 ∧
  (cube_edges D - gauge_redundancy = cube_cycle_rank) ∧
  (passive_field_edges D ≠ cube_cycle_rank)

theorem forcedClosure_holds (κ : ℝ) : ForcedClosure κ :=
  ⟨cube_cycle_rank_eq_5, physical_link_dof_eq_cycle_rank, seed_channel_count_ne_gauge_dof⟩

theorem forcedClosure_kappa_independent (κ κ' : ℝ) :
    ForcedClosure κ ↔ ForcedClosure κ' := Iff.rfl

theorem alphaInv_irreducible_under_closure :
    ∀ t : ℝ, 0 < t → ∃ κ : ℝ, 0 < κ ∧ ForcedClosure κ ∧ alphaInvK κ = t := by
  intro t ht
  have hne : Constants.alphaInv ≠ 0 := ne_of_gt alphaInv_pos
  refine ⟨t / Constants.alphaInv, div_pos ht alphaInv_pos, forcedClosure_holds _, ?_⟩
  unfold alphaInvK
  field_simp

def Pins (P : ℝ → Prop) (a : ℝ → ℝ) : Prop := ∃ t : ℝ, ∀ κ : ℝ, 0 < κ → P κ → a κ = t

theorem alpha_not_pinned_by_forcedClosure : ¬ Pins ForcedClosure alphaInvK := by
  rintro ⟨t, ht⟩

  have h1 : alphaInvK 1 = t := ht 1 (by norm_num) (forcedClosure_holds 1)
  have h2 : alphaInvK 2 = t := ht 2 (by norm_num) (forcedClosure_holds 2)
  have : alphaInvK 1 = alphaInvK 2 := by rw [h1, h2]
  have : (1 : ℝ) = 2 := alphaInvK_injective this
  norm_num at this

theorem kappa_blind_closure_cannot_pin
    {P : ℝ → Prop} (hconst : ∀ κ κ', P κ ↔ P κ') (hsat : ∃ κ, P κ) :
    ¬ Pins P alphaInvK := by
  rintro ⟨t, ht⟩
  obtain ⟨κ0, hκ0⟩ := hsat
  have hP1 : P 1 := (hconst κ0 1).mp hκ0
  have hP2 : P 2 := (hconst κ0 2).mp hκ0
  have e1 : alphaInvK 1 = t := ht 1 (by norm_num) hP1
  have e2 : alphaInvK 2 = t := ht 2 (by norm_num) hP2
  have : (1 : ℝ) = 2 := alphaInvK_injective (by rw [e1, e2])
  norm_num at this

theorem forcedClosure_plus_blind_conjunct_cannot_pin
    {Q : ℝ → Prop} (hQconst : ∀ κ κ', Q κ ↔ Q κ') (hQsat : ∃ κ, Q κ) :
    ¬ Pins (fun κ => ForcedClosure κ ∧ Q κ) alphaInvK := by
  apply kappa_blind_closure_cannot_pin
  · intro κ κ'
    exact ⟨fun h => ⟨forcedClosure_holds κ', (hQconst κ κ').mp h.2⟩,
           fun h => ⟨forcedClosure_holds κ, (hQconst κ' κ).mp h.2⟩⟩
  · obtain ⟨κ, hκ⟩ := hQsat
    exact ⟨κ, forcedClosure_holds κ, hκ⟩

theorem closure_selects_no_value (t₁ t₂ : ℝ) (h₁ : 0 < t₁) (h₂ : 0 < t₂) (hne : t₁ ≠ t₂) :
    ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ κ₁ ≠ κ₂ ∧
      alphaInvK κ₁ = t₁ ∧ alphaInvK κ₂ = t₂ := by
  obtain ⟨κ₁, hκ₁, _, he₁⟩ := alphaInv_irreducible_under_closure t₁ h₁
  obtain ⟨κ₂, hκ₂, _, he₂⟩ := alphaInv_irreducible_under_closure t₂ h₂
  refine ⟨κ₁, κ₂, hκ₁, hκ₂, ?_, he₁, he₂⟩
  intro hk
  exact hne (by rw [← he₁, ← he₂, hk])

end KappaGamma
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
