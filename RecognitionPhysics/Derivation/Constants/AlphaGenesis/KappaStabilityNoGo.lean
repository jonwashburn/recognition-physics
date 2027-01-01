import RecognitionPhysics.Derivation.Constants.AlphaGenesis.KappaGammaIrreducibility

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace KappaGamma

theorem pins_iff_at_most_one_positive_solution {a : ℝ → ℝ} (ha : Function.Injective a)
    (P : ℝ → Prop) :
    Pins P a ↔ ∀ κ₁ κ₂ : ℝ, 0 < κ₁ → 0 < κ₂ → P κ₁ → P κ₂ → κ₁ = κ₂ := by
  constructor
  · rintro ⟨t, ht⟩ κ₁ κ₂ hκ₁ hκ₂ hP₁ hP₂
    exact ha (by rw [ht κ₁ hκ₁ hP₁, ht κ₂ hκ₂ hP₂])
  · intro h
    by_cases hsat : ∃ κ₀, 0 < κ₀ ∧ P κ₀
    · obtain ⟨κ₀, hκ₀, hP₀⟩ := hsat
      exact ⟨a κ₀, fun κ hκ hP => congrArg a (h κ κ₀ hκ hκ₀ hP hP₀)⟩
    · exact ⟨0, fun κ hκ hP => (hsat ⟨κ, hκ, hP⟩).elim⟩

theorem not_pins_iff_two_distinct_positive_solutions {a : ℝ → ℝ}
    (ha : Function.Injective a) (P : ℝ → Prop) :
    ¬ Pins P a ↔ ∃ κ₁ κ₂ : ℝ, 0 < κ₁ ∧ 0 < κ₂ ∧ P κ₁ ∧ P κ₂ ∧ κ₁ ≠ κ₂ := by
  constructor
  · intro h
    by_contra hne
    apply h
    rw [pins_iff_at_most_one_positive_solution ha P]
    intro κ₁ κ₂ hκ₁ hκ₂ hP₁ hP₂
    by_contra hneq
    exact hne ⟨κ₁, κ₂, hκ₁, hκ₂, hP₁, hP₂, hneq⟩
  · rintro ⟨κ₁, κ₂, hκ₁, hκ₂, hP₁, hP₂, hne⟩ ⟨t, ht⟩
    exact hne (ha (by rw [ht κ₁ hκ₁ hP₁, ht κ₂ hκ₂ hP₂]))

def StableAt (P : ℝ → Prop) (κ : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ κ' : ℝ, |κ' - κ| < ε → P κ'

theorem stable_closure_cannot_pin {P : ℝ → Prop} {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hP₀ : P κ₀) (hstab : StableAt P κ₀) : ¬ Pins P alphaInvK := by
  obtain ⟨ε, hε, hball⟩ := hstab
  rw [not_pins_iff_two_distinct_positive_solutions alphaInvK_injective P]
  set δ := min (ε / 2) (κ₀ / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact ⟨κ₀, κ₀ + δ, hκ₀, by linarith, hP₀,
    hball (κ₀ + δ) (by rwa [add_sub_cancel_left, abs_of_pos hδ]),
    fun h => by linarith⟩

theorem kappa_blind_closure_cannot_pin_via_stability {P : ℝ → Prop}
    (hconst : ∀ κ κ', P κ ↔ P κ') (hsat : ∃ κ, P κ) : ¬ Pins P alphaInvK := by
  obtain ⟨κ₀, hκ₀⟩ := hsat
  have hP1 : P 1 := (hconst κ₀ 1).mp hκ₀
  exact stable_closure_cannot_pin (by norm_num) hP1
    ⟨1, by norm_num, fun κ' _ => (hconst 1 κ').mp hP1⟩

theorem pins_forces_knife_edge {P : ℝ → Prop} (hpin : Pins P alphaInvK) :
    ∀ κ₀ : ℝ, 0 < κ₀ → P κ₀ → ¬ StableAt P κ₀ :=
  fun _κ₀ hκ₀ hP₀ hstab => stable_closure_cannot_pin hκ₀ hP₀ hstab hpin

def unitBand (κ : ℝ) : Prop := (1 / 2 : ℝ) < κ ∧ κ < 3 / 2

theorem unitBand_not_kappa_blind : ¬ ∀ κ κ' : ℝ, unitBand κ ↔ unitBand κ' := by
  intro h
  have h3 : unitBand 3 := (h 1 3).mp ⟨by norm_num, by norm_num⟩
  norm_num [unitBand] at h3

theorem unitBand_stable_at_one : StableAt unitBand 1 := by
  refine ⟨1 / 2, by norm_num, fun κ' h => ?_⟩
  have hb := abs_lt.mp h
  exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

theorem unitBand_cannot_pin : ¬ Pins unitBand alphaInvK :=
  stable_closure_cannot_pin (by norm_num) ⟨by norm_num, by norm_num⟩
    unitBand_stable_at_one

end KappaGamma
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
