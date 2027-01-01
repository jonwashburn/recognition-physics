import Mathlib
import RecognitionPhysics.Derivation.Constants.AlphaGenesis.KappaGammaIrreducibility

namespace RecognitionPhysics.Derivation
namespace Constants
namespace AlphaGenesis
namespace CouplingNormalizationOrbit

noncomputable section

abbrev PosReal := {x : ℝ // 0 < x}

def scale (s κ : PosReal) : PosReal :=
  ⟨s.1 * κ.1, mul_pos s.2 κ.2⟩

theorem scale_transitive (κ κ' : PosReal) :
    ∃ s : PosReal, scale s κ = κ' := by
  let s : PosReal := ⟨κ'.1 / κ.1, div_pos κ'.2 κ.2⟩
  refine ⟨s, ?_⟩
  apply Subtype.ext
  change (κ'.1 / κ.1) * κ.1 = κ'.1
  exact div_mul_cancel₀ κ'.1 (ne_of_gt κ.2)

def ScaleInvariant (P : PosReal → Prop) : Prop :=
  ∀ s κ : PosReal, P (scale s κ) ↔ P κ

theorem ScaleInvariant.holds_everywhere {P : PosReal → Prop}
    (hP : ScaleInvariant P) (hsat : ∃ κ, P κ) :
    ∀ κ', P κ' := by
  obtain ⟨κ, hκ⟩ := hsat
  intro κ'
  obtain ⟨s, hs⟩ := scale_transitive κ κ'
  rw [← hs]
  exact (hP s κ).mpr hκ

def Identifies {α : Type*} (P : PosReal → Prop) (observable : PosReal → α) :
    Prop :=
  ∃ value : α, ∀ κ : PosReal, P κ → observable κ = value

def posOne : PosReal := ⟨1, by norm_num⟩
def posTwo : PosReal := ⟨2, by norm_num⟩

theorem scaleInvariant_cannot_identify_injective
    {α : Type*} {P : PosReal → Prop} {observable : PosReal → α}
    (hP : ScaleInvariant P) (hsat : ∃ κ, P κ)
    (hobs : Function.Injective observable) :
    ¬ Identifies P observable := by
  rintro ⟨value, hvalue⟩
  have hall := hP.holds_everywhere hsat
  have h1 : observable posOne = value := hvalue posOne (hall posOne)
  have h2 : observable posTwo = value := hvalue posTwo (hall posTwo)
  have h12 : posOne = posTwo := hobs (h1.trans h2.symm)
  have hv := congrArg Subtype.val h12
  norm_num [posOne, posTwo] at hv

def scaledInverse (S : ℝ) (κ : PosReal) : ℝ := κ.1 * S

theorem scaledInverse_injective {S : ℝ} (hS : 0 < S) :
    Function.Injective (scaledInverse S) := by
  intro κ κ' h
  apply Subtype.ext
  unfold scaledInverse at h
  exact mul_right_cancel₀ (ne_of_gt hS) h

theorem scaleInvariant_cannot_identify_scaledInverse
    {P : PosReal → Prop} (hP : ScaleInvariant P) (hsat : ∃ κ, P κ)
    {S : ℝ} (hS : 0 < S) :
    ¬ Identifies P (scaledInverse S) :=
  scaleInvariant_cannot_identify_injective hP hsat
    (scaledInverse_injective hS)

theorem identification_requires_symmetry_breaking
    {α : Type*} {P : PosReal → Prop} {observable : PosReal → α}
    (hsat : ∃ κ, P κ) (hobs : Function.Injective observable)
    (hid : Identifies P observable) :
    ¬ ScaleInvariant P := by
  intro hinv
  exact scaleInvariant_cannot_identify_injective hinv hsat hobs hid

structure InvariantAtom where
  pred : PosReal → Prop
  invariant : ScaleInvariant pred

inductive RelationalFormula where
  | atom : InvariantAtom → RelationalFormula
  | truth : RelationalFormula
  | falsity : RelationalFormula
  | neg : RelationalFormula → RelationalFormula
  | conj : RelationalFormula → RelationalFormula → RelationalFormula
  | disj : RelationalFormula → RelationalFormula → RelationalFormula
  | allNat : (ℕ → RelationalFormula) → RelationalFormula
  | existsNat : (ℕ → RelationalFormula) → RelationalFormula

namespace RelationalFormula

def eval : RelationalFormula → PosReal → Prop
  | .atom a, κ => a.pred κ
  | .truth, _ => True
  | .falsity, _ => False
  | .neg φ, κ => ¬ eval φ κ
  | .conj φ ψ, κ => eval φ κ ∧ eval ψ κ
  | .disj φ ψ, κ => eval φ κ ∨ eval ψ κ
  | .allNat φ, κ => ∀ n, eval (φ n) κ
  | .existsNat φ, κ => ∃ n, eval (φ n) κ

theorem eval_scaleInvariant (φ : RelationalFormula) :
    ScaleInvariant φ.eval := by
  induction φ with
  | atom a =>
      exact a.invariant
  | truth =>
      intro _s _κ
      rfl
  | falsity =>
      intro _s _κ
      rfl
  | neg φ ih =>
      intro s κ
      exact not_congr (ih s κ)
  | conj φ ψ ihφ ihψ =>
      intro s κ
      exact and_congr (ihφ s κ) (ihψ s κ)
  | disj φ ψ ihφ ihψ =>
      intro s κ
      exact or_congr (ihφ s κ) (ihψ s κ)
  | allNat φ ih =>
      intro s κ
      constructor
      · intro h n
        exact (ih n s κ).mp (h n)
      · intro h n
        exact (ih n s κ).mpr (h n)
  | existsNat φ ih =>
      intro s κ
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, (ih n s κ).mp hn⟩
      · rintro ⟨n, hn⟩
        exact ⟨n, (ih n s κ).mpr hn⟩

theorem cannot_identify_scaledInverse (φ : RelationalFormula)
    (hsat : ∃ κ, φ.eval κ) {S : ℝ} (hS : 0 < S) :
    ¬ Identifies φ.eval (scaledInverse S) :=
  scaleInvariant_cannot_identify_scaledInverse φ.eval_scaleInvariant hsat hS

end RelationalFormula

@[ext] structure GaugeMatterParams where
  kappa : ℝ
  charge : ℝ
  kappa_pos : 0 < kappa
  charge_pos : 0 < charge

def fieldRescale (s : PosReal) (p : GaugeMatterParams) :
    GaugeMatterParams where
  kappa := p.kappa / s.1 ^ 2
  charge := p.charge / s.1
  kappa_pos := div_pos p.kappa_pos (sq_pos_of_pos s.2)
  charge_pos := div_pos p.charge_pos s.2

@[simp] theorem fieldRescale_posOne (p : GaugeMatterParams) :
    fieldRescale posOne p = p := by
  apply GaugeMatterParams.ext <;>
    norm_num [fieldRescale, posOne]

theorem fieldRescale_scale (s t : PosReal)
    (p : GaugeMatterParams) :
    fieldRescale s (fieldRescale t p) =
      fieldRescale (scale s t) p := by
  apply GaugeMatterParams.ext
  · dsimp [fieldRescale, scale]
    field_simp [ne_of_gt s.2, ne_of_gt t.2]
  · dsimp [fieldRescale, scale]
    field_simp [ne_of_gt s.2, ne_of_gt t.2]

def physicalStrength (p : GaugeMatterParams) : ℝ :=
  p.charge ^ 2 / p.kappa

def inverseStrength (p : GaugeMatterParams) : ℝ :=
  p.kappa / p.charge ^ 2

theorem physicalStrength_pos (p : GaugeMatterParams) :
    0 < physicalStrength p :=
  div_pos (sq_pos_of_pos p.charge_pos) p.kappa_pos

theorem inverseStrength_pos (p : GaugeMatterParams) :
    0 < inverseStrength p :=
  div_pos p.kappa_pos (sq_pos_of_pos p.charge_pos)

theorem physicalStrength_fieldRescale (s : PosReal)
    (p : GaugeMatterParams) :
    physicalStrength (fieldRescale s p) = physicalStrength p := by
  unfold physicalStrength fieldRescale
  dsimp
  field_simp [ne_of_gt s.2, ne_of_gt p.kappa_pos]

theorem inverseStrength_fieldRescale (s : PosReal)
    (p : GaugeMatterParams) :
    inverseStrength (fieldRescale s p) = inverseStrength p := by
  unfold inverseStrength fieldRescale
  dsimp
  field_simp [ne_of_gt s.2, ne_of_gt p.charge_pos]

theorem inverseStrength_eq_inv_physicalStrength (p : GaugeMatterParams) :
    inverseStrength p = (physicalStrength p)⁻¹ := by
  unfold inverseStrength physicalStrength
  field_simp [ne_of_gt p.kappa_pos, ne_of_gt p.charge_pos]

theorem same_physicalStrength_gives_rescaling
    (p p' : GaugeMatterParams)
    (h : physicalStrength p = physicalStrength p') :
    ∃ s : PosReal, fieldRescale s p = p' := by
  let s : PosReal :=
    ⟨p.charge / p'.charge, div_pos p.charge_pos p'.charge_pos⟩
  refine ⟨s, ?_⟩
  apply GaugeMatterParams.ext
  · unfold physicalStrength at h
    dsimp [fieldRescale, s]
    field_simp [ne_of_gt p.kappa_pos, ne_of_gt p'.kappa_pos,
      ne_of_gt p.charge_pos, ne_of_gt p'.charge_pos] at h ⊢
    nlinarith [h]
  · dsimp [fieldRescale, s]
    field_simp [ne_of_gt p.charge_pos, ne_of_gt p'.charge_pos]

theorem same_physicalStrength_iff_rescaling
    (p p' : GaugeMatterParams) :
    physicalStrength p = physicalStrength p' ↔
      ∃ s : PosReal, fieldRescale s p = p' := by
  constructor
  · exact same_physicalStrength_gives_rescaling p p'
  · rintro ⟨s, rfl⟩
    exact (physicalStrength_fieldRescale s p).symm

theorem kappa_not_normalization_invariant (p : GaugeMatterParams) :
    ∃ s : PosReal,
      (fieldRescale s p).kappa ≠ p.kappa ∧
      physicalStrength (fieldRescale s p) = physicalStrength p := by
  let s : PosReal := posTwo
  refine ⟨s, ?_, physicalStrength_fieldRescale s p⟩
  dsimp [fieldRescale, s, posTwo]
  intro h
  have hp := p.kappa_pos
  nlinarith

def OrbitInvariant (P : GaugeMatterParams → Prop) : Prop :=
  ∀ s : PosReal, ∀ p : GaugeMatterParams,
    P (fieldRescale s p) ↔ P p

def FactorsThroughPhysicalStrength (P : GaugeMatterParams → Prop) : Prop :=
  ∃ Q : ℝ → Prop, ∀ p : GaugeMatterParams,
    P p ↔ Q (physicalStrength p)

theorem orbitInvariant_iff_factorsThroughPhysicalStrength
    (P : GaugeMatterParams → Prop) :
    OrbitInvariant P ↔ FactorsThroughPhysicalStrength P := by
  constructor
  · intro hP
    refine ⟨fun g => ∃ p : GaugeMatterParams,
      physicalStrength p = g ∧ P p, ?_⟩
    intro p
    constructor
    · intro hp
      exact ⟨p, rfl, hp⟩
    · rintro ⟨p', hstrength, hp'⟩
      obtain ⟨s, hs⟩ :=
        (same_physicalStrength_iff_rescaling p' p).mp hstrength
      have hrescaled : P (fieldRescale s p') := (hP s p').mpr hp'
      simpa [hs] using hrescaled
  · rintro ⟨Q, hQ⟩
    intro s p
    rw [hQ (fieldRescale s p), hQ p,
      physicalStrength_fieldRescale]

def IdentifiesOnParams {α : Type*}
    (P : GaugeMatterParams → Prop)
    (observable : GaugeMatterParams → α) : Prop :=
  ∃ value : α, ∀ p : GaugeMatterParams,
    P p → observable p = value

theorem orbitInvariant_cannot_identify_kappa
    {P : GaugeMatterParams → Prop}
    (hP : OrbitInvariant P)
    (hsat : ∃ p, P p) :
    ¬ IdentifiesOnParams P GaugeMatterParams.kappa := by
  rintro ⟨value, hvalue⟩
  obtain ⟨p, hp⟩ := hsat
  obtain ⟨s, hkappa, _⟩ := kappa_not_normalization_invariant p
  have hp' : P (fieldRescale s p) := (hP s p).mpr hp
  have hscaled := hvalue (fieldRescale s p) hp'
  have horiginal := hvalue p hp
  exact hkappa (hscaled.trans horiginal.symm)

def strengthLevel (c : ℝ) : GaugeMatterParams → Prop :=
  fun p => physicalStrength p = c

theorem strengthLevel_invariant (c : ℝ) :
    OrbitInvariant (strengthLevel c) := by
  intro s p
  simp only [strengthLevel, physicalStrength_fieldRescale]

def diagonalParams (c : PosReal) : GaugeMatterParams where
  kappa := c.1
  charge := c.1
  kappa_pos := c.2
  charge_pos := c.2

theorem physicalStrength_diagonalParams (c : PosReal) :
    physicalStrength (diagonalParams c) = c.1 := by
  unfold physicalStrength diagonalParams
  dsimp
  field_simp [ne_of_gt c.2]

theorem strengthLevel_satisfiable (c : PosReal) :
    ∃ p, strengthLevel c.1 p :=
  ⟨diagonalParams c, physicalStrength_diagonalParams c⟩

theorem strengthLevel_identifies_physicalStrength (c : PosReal) :
    IdentifiesOnParams (strengthLevel c.1) physicalStrength :=
  ⟨c.1, by
    intro p hp
    exact hp⟩

theorem strengthLevel_identifies_strength_not_kappa (c : PosReal) :
    IdentifiesOnParams (strengthLevel c.1) physicalStrength ∧
    ¬ IdentifiesOnParams (strengthLevel c.1) GaugeMatterParams.kappa := by
  constructor
  · exact strengthLevel_identifies_physicalStrength c
  · exact orbitInvariant_cannot_identify_kappa
      (strengthLevel_invariant c.1)
      (strengthLevel_satisfiable c)

open KappaGamma

def forcedClosureAtom : InvariantAtom where
  pred := fun κ => ForcedClosure κ.1
  invariant := by
    intro s κ
    exact forcedClosure_kappa_independent _ _

def forcedClosureFormula : RelationalFormula :=
  .atom forcedClosureAtom

theorem forcedClosureFormula_satisfiable :
    ∃ κ, forcedClosureFormula.eval κ :=
  ⟨posOne, forcedClosure_holds posOne.1⟩

theorem forcedClosureFormula_cannot_identify
    {S : ℝ} (hS : 0 < S) :
    ¬ Identifies forcedClosureFormula.eval (scaledInverse S) :=
  forcedClosureFormula.cannot_identify_scaledInverse
    forcedClosureFormula_satisfiable hS

end
end CouplingNormalizationOrbit
end AlphaGenesis
end Constants
end RecognitionPhysics.Derivation
