import RecognitionPhysics.Derivation.Constants.JointFeasibility
import RecognitionPhysics.Derivation.ConstantsOfNature.ParameterTarget

namespace RecognitionPhysics.Derivation.Constants.PhysicalTableSelection

noncomputable section

open UnitTable UnitEquivalence ParameterContrast ParameterIdentifiability JointFeasibility
open RecognitionPhysics.Derivation.ConstantsOfNature

variable {I B : Type} [Fintype I] [Fintype B]

/-- In this particular family of possible worlds every real parameter table fitting
    the observations is admitted. A narrower physical family may behave differently. -/
theorem all_fits_selection (D : I → B → ℤ) (A : I → SMParameter → ℤ) (r y : Positive I) :
    FullSMSelection (Fits D A r y) id ↔
      (∀ z, Balanced D z → Balanced A z → monomial z r = monomial z y) ∧
      ∀ j, ∃ z, Extracts D A j z := by
  rw [← unique_fit_iff]
  constructor
  · rintro ⟨⟨p, hp⟩, v, h⟩
    exact ⟨p, hp, fun q hq => (h q hq).trans (h p hp).symm⟩
  · rintro ⟨p, hp, h⟩
    exact ⟨⟨p, hp⟩, p, h⟩

/-- For an independently supplied physical family, a response law and enough
    isolating products turn the public pairwise criterion into a comparison of data. -/
theorem physical_selection_iff {World : Type*} (physical : World → Prop)
    (readout : World → SMTable) (data : World → Positive I)
    (D : I → B → ℤ) (A : I → SMParameter → ℤ) (r : Positive I)
    (hreal : ∃ w, physical w)
    (hfit : ∀ w, physical w → Fits D A r (data w) (readout w))
    (hsep : ∀ j, ∃ z, Extracts D A j z) :
    FullSMSelection physical readout ↔
      ∀ w, physical w → ∀ v, physical v → Equivalent D (data w) (data v) := by
  constructor
  · rintro ⟨_, value, h⟩ w hw v hv
    have he : readout w = readout v := (h w hw).trans (h v hv).symm
    have hh := hfit w hw
    rw [he] at hh
    exact same_orbit hh (hfit v hv)
  · intro h
    apply (full_selection_iff_pairwise physical readout hreal).2
    intro w hw v hv _
    funext j
    obtain ⟨z, hz⟩ := hsep j
    rw [recover hz (hfit w hw), recover hz (hfit v hv)]
    rw [(equivalent_iff_all D _ _).1 (h w hw v hv) z hz.1]

/-- The list of products depends only on the dimensions. The readout and the
    assertion that it generates the data are separate hypotheses. -/
theorem finite_physical_criterion (D : I → B → ℤ) :
    ∃ Z : I → I → ℤ, (∀ i, Balanced D (Z i)) ∧
      ∀ {World : Type} (physical : World → Prop) (readout : World → SMTable)
        (data : World → Positive I) (A : I → SMParameter → ℤ) (r : Positive I),
        (∃ w, physical w) →
        (∀ w, physical w → Fits D A r (data w) (readout w)) →
        (∀ j, ∃ z, Extracts D A j z) →
        (FullSMSelection physical readout ↔
          ∀ w, physical w → ∀ v, physical v →
            ∀ i, monomial (Z i) (data w) = monomial (Z i) (data v)) := by
  obtain ⟨Z, hb, he⟩ := finite_classification D
  refine ⟨Z, hb, ?_⟩
  intro World physical readout data A r hreal hfit hsep
  rw [physical_selection_iff physical readout data D A r hreal hfit hsep]
  simp only [he]

end

end RecognitionPhysics.Derivation.Constants.PhysicalTableSelection
