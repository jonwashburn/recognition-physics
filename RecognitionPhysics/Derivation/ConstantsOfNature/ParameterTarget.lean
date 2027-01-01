import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic

/-!
# When does a readout determine a table?

For a given family of possible worlds, a full selection requires a
common value in every admitted world. A pair that gives different
readouts refutes that requirement. The counts here are the sizes of
the specified lists of parameters.
-/

noncomputable section
namespace RecognitionPhysics.Derivation.ConstantsOfNature

inductive SMParameter
  | hypercharge | weak | strong
  | higgsMassSquared | higgsQuartic
  | electronYukawa | muonYukawa | tauYukawa
  | upYukawa | charmYukawa | topYukawa
  | downYukawa | strangeYukawa | bottomYukawa
  | ckm12 | ckm13 | ckm23 | ckmPhase | strongCP
  deriving DecidableEq, Fintype, Repr

inductive NeutrinoParameter
  | massSquared1 | massSquared2 | massSquared3
  | pmns12 | pmns13 | pmns23 | diracPhase
  deriving DecidableEq, Fintype, Repr

inductive NeutrinoNature | dirac | majorana
  deriving DecidableEq, Fintype, Repr

inductive MajoranaPhase | first | second
  deriving DecidableEq, Fintype, Repr

theorem sm_parameter_count : Fintype.card SMParameter = 19 := by decide
theorem neutrino_parameter_count : Fintype.card NeutrinoParameter = 7 := by decide
theorem majorana_phase_count : Fintype.card MajoranaPhase = 2 := by decide

abbrev SMTable := SMParameter → ℝ
abbrev NeutrinoTable := NeutrinoParameter → ℝ

structure TableDerivation (World : Type*) (physical : World → Prop)
    (readout : World → SMTable) where
  value : SMTable
  realized : ∃ w, physical w
  selected : ∀ w, physical w → readout w = value

def FullSMSelection {World : Type*} (physical : World → Prop)
    (readout : World → SMTable) : Prop :=
  (∃ w, physical w) ∧ ∃ value, ∀ w, physical w → readout w = value

theorem full_selection_iff_pairwise {World : Type*}
    (physical : World → Prop) (readout : World → SMTable)
    (hreal : ∃ w, physical w) :
    FullSMSelection physical readout ↔
      Set.Pairwise {w | physical w} (fun x y => readout x = readout y) := by
  have hn : ({w | physical w} : Set World).Nonempty := hreal
  constructor
  · rintro ⟨_, h⟩
    exact (hn.pairwise_eq_iff_exists_eq).mpr h
  · intro h
    exact ⟨hreal, (hn.pairwise_eq_iff_exists_eq).mp h⟩

theorem distinct_readouts_refute_selection {World : Type*}
    (physical : World → Prop) (readout : World → SMTable)
    {x y : World} (hx : physical x) (hy : physical y)
    (hxy : readout x ≠ readout y) : ¬ FullSMSelection physical readout := by
  rintro ⟨_, value, h⟩
  exact hxy ((h x hx).trans (h y hy).symm)

structure ConstantsReadout where
  sm : SMTable
  neutrino : NeutrinoTable
  nature : NeutrinoNature
  majoranaPhases : nature = .majorana → MajoranaPhase → ℝ

def FullConstantsSelection {World : Type*} (physical : World → Prop)
    (readout : World → ConstantsReadout) : Prop :=
  (∃ w, physical w) ∧ ∃ value, ∀ w, physical w → readout w = value

end RecognitionPhysics.Derivation.ConstantsOfNature
