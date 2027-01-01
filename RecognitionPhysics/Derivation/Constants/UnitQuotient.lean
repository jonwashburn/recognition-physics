import RecognitionPhysics.Derivation.Constants.KDisplay

namespace RecognitionPhysics.Derivation.Constants.UnitQuotient

open RSUnits

def representative (v t : ℝ) : RSUnits := ⟨t, v * t, v, rfl⟩

theorem equivalence_iff (u v : RSUnits) :
    UnitsEquivalent u v ↔ u.c = v.c ∧ (u.tau0 = 0 ↔ v.tau0 = 0) := by
  constructor
  · rintro ⟨hc, a, ha, ht, _⟩
    exact ⟨hc, by simp [ht, ha]⟩
  · rintro ⟨hc, hz⟩
    have hl (a : ℝ) (ht : v.tau0 = a * u.tau0) : v.ell0 = a * u.ell0 := by
      rw [← v.c_ell0_tau0, ← u.c_ell0_tau0, hc, ht]
      ring
    by_cases hu : u.tau0 = 0
    · have ht : v.tau0 = 1 * u.tau0 := by rw [hz.mp hu, hu, one_mul]
      exact ⟨hc, 1, one_ne_zero, ht, hl _ ht⟩
    · have hv : v.tau0 ≠ 0 := mt hz.mpr hu
      have ht : v.tau0 = v.tau0 / u.tau0 * u.tau0 := (div_mul_cancel₀ _ hu).symm
      exact ⟨hc, v.tau0 / u.tau0, div_ne_zero hv hu, ht, hl _ ht⟩

theorem physical_equivalence {u v : RSUnits} (hu : 0 < u.tau0) (hv : 0 < v.tau0) :
    UnitsEquivalent u v ↔ u.c = v.c := by
  simp [equivalence_iff, hu.ne.symm, hv.ne.symm]

theorem invariant_iff {α : Type*} (f : RSUnits → α) :
    (∀ u v, UnitsEquivalent u v → f u = f v) ↔
      ∃ g h : ℝ → α, (∀ u : RSUnits, u.tau0 ≠ 0 → f u = g u.c) ∧
        (∀ u : RSUnits, u.tau0 = 0 → f u = h u.c) := by
  constructor
  · intro hinv
    refine ⟨fun c => f (representative c 1), fun c => f (representative c 0), ?_, ?_⟩
    · intro u hu
      exact hinv _ _ ((equivalence_iff ..).mpr ⟨rfl, by simp [representative, hu]⟩)
    · intro u hu
      exact hinv _ _ ((equivalence_iff ..).mpr ⟨rfl, by simp [representative, hu]⟩)
  · rintro ⟨g, h, hg, hh⟩ u v huv
    obtain ⟨hc, hz⟩ := (equivalence_iff ..).mp huv
    by_cases hu : u.tau0 = 0
    · rw [hh u hu, hh v (hz.mp hu), hc]
    · rw [hg u hu, hg v (mt hz.mpr hu), hc]

theorem unique_speed_function {α : Type*} (f : RSUnits → α)
    (hf : ∀ u v, 0 < u.tau0 → 0 < v.tau0 → UnitsEquivalent u v → f u = f v) :
    ∃! g : ℝ → α, ∀ u : RSUnits, 0 < u.tau0 → f u = g u.c := by
  refine ⟨fun c => f (representative c 1), ?_, ?_⟩
  · intro u hu
    exact hf u (representative u.c 1) hu one_pos ((physical_equivalence hu one_pos).mpr rfl)
  · intro g hg
    funext c
    exact (hg (representative c 1) one_pos).symm

theorem zero_tick_not_equivalent (c : ℝ) :
    ¬ UnitsEquivalent (representative c 0) (representative c 1) := by
  simp [equivalence_iff, representative]

end RecognitionPhysics.Derivation.Constants.UnitQuotient
