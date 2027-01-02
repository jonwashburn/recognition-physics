import RecognitionPhysics.Derivation.ConstantsOfNature.SelectionByEntries
import RecognitionPhysics.Derivation.ConstantsOfNature.NeutrinoWeightTotal

/-! Split the seven neutrino entries into three squared masses and four mixing
entries. The conditional phase function stays paired with the nature tag. -/

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout

abbrev Mixing := Fin 4 → ℝ

def spectrum (x : ConstantsReadout) : SquaredSpectrum :=
  ![x.neutrino .massSquared1, x.neutrino .massSquared2, x.neutrino .massSquared3]

def mixing (x : ConstantsReadout) : Mixing :=
  ![x.neutrino .pmns12, x.neutrino .pmns13, x.neutrino .pmns23, x.neutrino .diracPhase]

structure TaggedPhases where
  nature : NeutrinoNature
  phases : nature = .majorana → MajoranaPhase → ℝ

def tagged (x : ConstantsReadout) : TaggedPhases := ⟨x.nature, x.majoranaPhases⟩

def assemble (p : SMTable) (s : SquaredSpectrum) (m : Mixing)
    (t : TaggedPhases) : ConstantsReadout where
  sm := p
  neutrino
    | .massSquared1 => s 0
    | .massSquared2 => s 1
    | .massSquared3 => s 2
    | .pmns12 => m 0
    | .pmns13 => m 1
    | .pmns23 => m 2
    | .diracPhase => m 3
  nature := t.nature
  majoranaPhases := t.phases

theorem spectrum_assemble (p : SMTable) (s : SquaredSpectrum) (m : Mixing)
    (t : TaggedPhases) : spectrum (assemble p s m t) = s := by
  funext i
  fin_cases i <;> rfl

theorem mixing_assemble (p : SMTable) (s : SquaredSpectrum) (m : Mixing)
    (t : TaggedPhases) : mixing (assemble p s m t) = m := by
  funext i
  fin_cases i <;> rfl

theorem assemble_parts (x : ConstantsReadout) :
    assemble x.sm (spectrum x) (mixing x) (tagged x) = x := by
  refine (readout_eq_iff _ _).mpr ⟨fun _ => rfl, ?_, rfl, fun _ _ _ => rfl⟩
  intro i
  cases i <;> rfl

def parts : ConstantsReadout ≃ SMTable × SquaredSpectrum × Mixing × TaggedPhases where
  toFun x := (x.sm, spectrum x, mixing x, tagged x)
  invFun u := assemble u.1 u.2.1 u.2.2.1 u.2.2.2
  left_inv := assemble_parts
  right_inv := by
    rintro ⟨p, s, m, t⟩
    dsimp only
    rw [spectrum_assemble, mixing_assemble]
    rfl

theorem eq_by_parts (x y : ConstantsReadout) :
    x = y ↔ x.sm = y.sm ∧ spectrum x = spectrum y ∧
      mixing x = mixing y ∧ tagged x = tagged y := by
  rw [← parts.injective.eq_iff]
  simp only [parts, Equiv.coe_fn_mk, Prod.mk.injEq]

/-- This product hypothesis allows every combination of admissible blocks. -/
def completions (S : SMTable → Prop) (M : SquaredSpectrum → Prop)
    (U : Mixing → Prop) (T : TaggedPhases → Prop) (x : ConstantsReadout) : Prop :=
  S x.sm ∧ M (spectrum x) ∧ U (mixing x) ∧ T (tagged x)

theorem completed {S : SMTable → Prop} {M : SquaredSpectrum → Prop}
    {U : Mixing → Prop} {T : TaggedPhases → Prop}
    {p : SMTable} {s : SquaredSpectrum} {m : Mixing} {t : TaggedPhases}
    (hp : S p) (hs : M s) (hm : U m) (ht : T t) :
    completions S M U T (assemble p s m t) := by
  unfold completions
  rw [spectrum_assemble, mixing_assemble]
  exact ⟨hp, hs, hm, ht⟩

theorem completion_exists (S : SMTable → Prop) (M : SquaredSpectrum → Prop)
    (U : Mixing → Prop) (T : TaggedPhases → Prop) :
    (∃ x, completions S M U T x) ↔ (∃ p, S p) ∧ (∃ s, M s) ∧
      (∃ m, U m) ∧ ∃ t, T t := by
  constructor
  · rintro ⟨x, hp, hs, hm, ht⟩
    exact ⟨⟨_, hp⟩, ⟨_, hs⟩, ⟨_, hm⟩, ⟨_, ht⟩⟩
  · rintro ⟨⟨_, hp⟩, ⟨_, hs⟩, ⟨_, hm⟩, ⟨_, ht⟩⟩
    exact ⟨_, completed hp hs hm ht⟩

theorem selection_by_blocks (S : SMTable → Prop) (M : SquaredSpectrum → Prop)
    (U : Mixing → Prop) (T : TaggedPhases → Prop) :
    FullConstantsSelection (completions S M U T) id ↔
      (∃! p, S p) ∧ (∃! s, M s) ∧ (∃! m, U m) ∧ ∃! t, T t := by
  rw [full_selection_iff_agreement]
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    obtain ⟨hp, hs, hm, ht⟩ := hx
    have hx : completions S M U T x := ⟨hp, hs, hm, ht⟩
    refine ⟨⟨_, hp, ?_⟩, ⟨_, hs, ?_⟩, ⟨_, hm, ?_⟩, ⟨_, ht, ?_⟩⟩
    · exact fun p h' => congrArg ConstantsReadout.sm (h _ x (completed h' hs hm ht) hx)
    · intro s h'
      simpa only [id_eq, spectrum_assemble] using
        congrArg spectrum (h _ x (completed hp h' hm ht) hx)
    · intro m h'
      simpa only [id_eq, mixing_assemble] using
        congrArg mixing (h _ x (completed hp hs h' ht) hx)
    · exact fun t h' => congrArg tagged (h _ x (completed hp hs hm h') hx)
  · rintro ⟨hp, hs, hm, ht⟩
    exact ⟨(completion_exists S M U T).mpr
      ⟨hp.exists, hs.exists, hm.exists, ht.exists⟩,
      fun x y hx hy => (eq_by_parts x y).mpr
        ⟨hp.unique hx.1 hy.1, hs.unique hx.2.1 hy.2.1,
         hm.unique hx.2.2.1 hy.2.2.1, ht.unique hx.2.2.2 hy.2.2.2⟩⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

end
