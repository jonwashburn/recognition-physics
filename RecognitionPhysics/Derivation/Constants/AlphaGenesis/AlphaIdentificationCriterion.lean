import RecognitionPhysics.Derivation.Constants.AlphaGenesis.CouplingStrengthGenesis
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.StrengthIdentificationTarget

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.StrengthIdentificationTarget

open CouplingNormalizationOrbit CouplingStrengthGenesis

theorem physicalAlphaClosureTarget_iff (P : GaugeMatterParams → Prop) (a : ℝ) :
    PhysicalAlphaClosureTarget P a ↔
      0 < a ∧ ∀ p, P p ↔ physicalStrength p = 4 * Real.pi * a := by
  have hπ : 0 < 4 * Real.pi := by positivity
  constructor
  · rintro ⟨hi, hs, hd, ha⟩
    obtain ⟨c, hc⟩ := successful_orbit_selector_is_strengthLevel hi hs hd
    obtain ⟨p, hp⟩ := hs
    have ha0 : 0 < a := by
      rw [ha p hp]
      exact div_pos (physicalStrength_pos p) hπ
    have he : c.val = 4 * Real.pi * a := by
      have hx : physicalStrength p = c.val := (hc p).mp hp
      rw [← hx, ha p hp]
      field_simp
    refine ⟨ha0, fun u => ?_⟩
    rw [hc u]
    unfold strengthLevel
    rw [he]
  · rintro ⟨ha, hp⟩
    let c : PosReal := ⟨4 * Real.pi * a, mul_pos hπ ha⟩
    have he : P = strengthLevel c.val := funext fun p => propext (hp p)
    rw [he]
    refine ⟨strengthLevel_invariant _, strengthLevel_satisfiable c,
      strengthLevel_identifies_physicalStrength c, ?_⟩
    intro p h
    change physicalStrength p = 4 * Real.pi * a at h
    rw [h]
    field_simp

theorem some_predicate_meets_target_iff_positive (a : ℝ) :
    (∃ P, PhysicalAlphaClosureTarget P a) ↔ 0 < a := by
  constructor
  · rintro ⟨P, h⟩
    exact ((physicalAlphaClosureTarget_iff P a).mp h).1
  · intro ha
    exact ⟨strengthLevel (4 * Real.pi * a),
      (physicalAlphaClosureTarget_iff _ _).mpr ⟨ha, fun _ => Iff.rfl⟩⟩

theorem fixed_predicate_has_unique_alpha {P : GaugeMatterParams → Prop} {a b : ℝ}
    (ha : PhysicalAlphaClosureTarget P a) (hb : PhysicalAlphaClosureTarget P b) : a = b := by
  obtain ⟨p, hp⟩ := ha.2.1
  exact (ha.2.2.2 p hp).trans (hb.2.2.2 p hp).symm

theorem target_cannot_identify_kappa {P : GaugeMatterParams → Prop} {a : ℝ}
    (h : PhysicalAlphaClosureTarget P a) :
    ¬ IdentifiesOnParams P GaugeMatterParams.kappa :=
  orbitInvariant_cannot_identify_kappa h.1 h.2.1

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.StrengthIdentificationTarget
