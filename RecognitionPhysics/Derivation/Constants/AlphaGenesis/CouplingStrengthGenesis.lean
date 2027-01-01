import RecognitionPhysics.Derivation.Constants.AlphaGenesis.CouplingNormalizationOrbit

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace CouplingStrengthGenesis

open CouplingNormalizationOrbit

noncomputable section

def matterChargeRescale (t : PosReal) (p : GaugeMatterParams) :
    GaugeMatterParams where
  kappa := p.kappa
  charge := t.1 * p.charge
  kappa_pos := p.kappa_pos
  charge_pos := mul_pos t.2 p.charge_pos

@[simp] theorem matterChargeRescale_posOne (p : GaugeMatterParams) :
    matterChargeRescale posOne p = p := by
  apply GaugeMatterParams.ext <;>
    norm_num [matterChargeRescale, posOne]

theorem matterChargeRescale_scale (s t : PosReal)
    (p : GaugeMatterParams) :
    matterChargeRescale s (matterChargeRescale t p) =
      matterChargeRescale (scale s t) p := by
  apply GaugeMatterParams.ext
  · rfl
  · dsimp [matterChargeRescale, scale]
    ring

theorem physicalStrength_matterChargeRescale (t : PosReal)
    (p : GaugeMatterParams) :
    physicalStrength (matterChargeRescale t p) =
      t.1 ^ 2 * physicalStrength p := by
  unfold physicalStrength matterChargeRescale
  dsimp
  ring

theorem matterChargeRescale_posTwo_changes_strength
    (p : GaugeMatterParams) :
    physicalStrength (matterChargeRescale posTwo p) ≠
      physicalStrength p := by
  rw [physicalStrength_matterChargeRescale]
  norm_num [posTwo]
  nlinarith [physicalStrength_pos p]

theorem matterChargeRescale_posTwo_crosses_fieldOrbit
    (p : GaugeMatterParams) :
    ¬ ∃ s : PosReal,
      fieldRescale s p = matterChargeRescale posTwo p := by
  rintro ⟨s, hs⟩
  have hstrength := congrArg physicalStrength hs
  rw [physicalStrength_fieldRescale,
    physicalStrength_matterChargeRescale] at hstrength
  norm_num [posTwo] at hstrength
  nlinarith [physicalStrength_pos p]

def kineticOnlyRescale (t : PosReal) (p : GaugeMatterParams) :
    GaugeMatterParams where
  kappa := t.1 * p.kappa
  charge := p.charge
  kappa_pos := mul_pos t.2 p.kappa_pos
  charge_pos := p.charge_pos

theorem physicalStrength_kineticOnlyRescale (t : PosReal)
    (p : GaugeMatterParams) :
    physicalStrength (kineticOnlyRescale t p) =
      physicalStrength p / t.1 := by
  unfold physicalStrength kineticOnlyRescale
  dsimp
  field_simp [ne_of_gt t.2, ne_of_gt p.kappa_pos]

theorem kineticOnlyRescale_posTwo_changes_strength
    (p : GaugeMatterParams) :
    physicalStrength (kineticOnlyRescale posTwo p) ≠
      physicalStrength p := by
  rw [physicalStrength_kineticOnlyRescale]
  norm_num [posTwo]
  nlinarith [physicalStrength_pos p]

def ChargeScaleBlind (P : GaugeMatterParams → Prop) : Prop :=
  ∀ t : PosReal, ∀ p : GaugeMatterParams,
    P (matterChargeRescale t p) ↔ P p

theorem chargeScaleBlind_cannot_identify_physicalStrength
    {P : GaugeMatterParams → Prop}
    (hP : ChargeScaleBlind P)
    (hsat : ∃ p, P p) :
    ¬ IdentifiesOnParams P physicalStrength := by
  rintro ⟨value, hvalue⟩
  obtain ⟨p, hp⟩ := hsat
  have hp' : P (matterChargeRescale posTwo p) :=
    (hP posTwo p).mpr hp
  have horiginal := hvalue p hp
  have hscaled := hvalue (matterChargeRescale posTwo p) hp'
  have hsame :
      physicalStrength (matterChargeRescale posTwo p) =
        physicalStrength p :=
    hscaled.trans horiginal.symm
  exact matterChargeRescale_posTwo_changes_strength p hsame

theorem selector_requires_chargeScaleSensitivity
    {P : GaugeMatterParams → Prop}
    (hsat : ∃ p, P p)
    (hidentifies : IdentifiesOnParams P physicalStrength) :
    ¬ ChargeScaleBlind P := by
  intro hblind
  exact
    chargeScaleBlind_cannot_identify_physicalStrength hblind hsat
      hidentifies

def liftKappaCondition (K : ℝ → Prop) : GaugeMatterParams → Prop :=
  fun p => K p.kappa

theorem liftKappaCondition_chargeScaleBlind (K : ℝ → Prop) :
    ChargeScaleBlind (liftKappaCondition K) := by
  intro t p
  rfl

theorem liftKappaCondition_cannot_identify_physicalStrength
    {K : ℝ → Prop}
    (hsat : ∃ p : GaugeMatterParams, liftKappaCondition K p) :
    ¬ IdentifiesOnParams (liftKappaCondition K) physicalStrength :=
  chargeScaleBlind_cannot_identify_physicalStrength
    (liftKappaCondition_chargeScaleBlind K) hsat

theorem forcedClosure_cannot_identify_physicalStrength :
    ¬ IdentifiesOnParams
      (liftKappaCondition KappaGamma.ForcedClosure) physicalStrength :=
  liftKappaCondition_cannot_identify_physicalStrength
    ⟨diagonalParams posOne, KappaGamma.forcedClosure_holds _⟩

def liftChargeCondition (Q : ℝ → Prop) : GaugeMatterParams → Prop :=
  fun p => Q p.charge

def KineticCoefficientBlind (P : GaugeMatterParams → Prop) : Prop :=
  ∀ t : PosReal, ∀ p : GaugeMatterParams,
    P (kineticOnlyRescale t p) ↔ P p

theorem liftChargeCondition_kineticCoefficientBlind (Q : ℝ → Prop) :
    KineticCoefficientBlind (liftChargeCondition Q) := by
  intro t p
  rfl

theorem kineticCoefficientBlind_cannot_identify_physicalStrength
    {P : GaugeMatterParams → Prop}
    (hP : KineticCoefficientBlind P)
    (hsat : ∃ p, P p) :
    ¬ IdentifiesOnParams P physicalStrength := by
  rintro ⟨value, hvalue⟩
  obtain ⟨p, hp⟩ := hsat
  have hp' : P (kineticOnlyRescale posTwo p) :=
    (hP posTwo p).mpr hp
  have horiginal := hvalue p hp
  have hscaled := hvalue (kineticOnlyRescale posTwo p) hp'
  have hsame :
      physicalStrength (kineticOnlyRescale posTwo p) =
        physicalStrength p :=
    hscaled.trans horiginal.symm
  exact kineticOnlyRescale_posTwo_changes_strength p hsame

theorem liftChargeCondition_cannot_identify_physicalStrength
    {Q : ℝ → Prop}
    (hsat : ∃ p : GaugeMatterParams, liftChargeCondition Q p) :
    ¬ IdentifiesOnParams (liftChargeCondition Q) physicalStrength :=
  kineticCoefficientBlind_cannot_identify_physicalStrength
    (liftChargeCondition_kineticCoefficientBlind Q) hsat

theorem successful_orbit_selector_is_strengthLevel
    {P : GaugeMatterParams → Prop}
    (hfield : OrbitInvariant P)
    (hsat : ∃ p, P p)
    (hidentifies : IdentifiesOnParams P physicalStrength) :
    ∃ c : PosReal, ∀ p : GaugeMatterParams,
      P p ↔ strengthLevel c.1 p := by
  obtain ⟨p₀, hp₀⟩ := hsat
  obtain ⟨value, hvalue⟩ := hidentifies
  have hvalue_pos : 0 < value := by
    rw [← hvalue p₀ hp₀]
    exact physicalStrength_pos p₀
  refine ⟨⟨value, hvalue_pos⟩, ?_⟩
  intro p
  change P p ↔ physicalStrength p = value
  constructor
  · exact fun hp => hvalue p hp
  · intro hp
    have hsame : physicalStrength p₀ = physicalStrength p :=
      (hvalue p₀ hp₀).trans hp.symm
    obtain ⟨s, hs⟩ :=
      (same_physicalStrength_iff_rescaling p₀ p).mp hsame
    have hrescaled : P (fieldRescale s p₀) :=
      (hfield s p₀).mpr hp₀
    simpa [hs] using hrescaled

theorem strengthLevel_not_chargeScaleBlind (c : PosReal) :
    ¬ ChargeScaleBlind (strengthLevel c.1) :=
  selector_requires_chargeScaleSensitivity
    (strengthLevel_satisfiable c)
    (strengthLevel_identifies_physicalStrength c)

end

end CouplingStrengthGenesis
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
