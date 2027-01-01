import RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormRepresentation

noncomputable section
open scoped InnerProductSpace
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormCharacterization
open RecognitionPhysics.ConstantsOfNature.NativeSemiboundedFormCompletion NativeSemiboundedFormOperator
open NativeSemiboundedFormRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (d : Data E) (hd : Dense (d.A.domain : Set E))

theorem variational_form_vector (q : FormCompletion d) (y : E)
    (hform : ∀ w : FormCompletion d,
      completedEnergyForm d w q = inner ℂ (completedInclusion d w) y) :
    q = (completedInclusion d).adjoint
      (y + ((1 - d.level : ℝ) : ℂ) • completedInclusion d q) := by
  apply ext_inner_left ℂ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right, inner_smul_right]
  have hw := hform w
  change inner ℂ w q - ((1 - d.level : ℝ) : ℂ) *
      inner ℂ (completedInclusion d w) (completedInclusion d q) =
    inner ℂ (completedInclusion d w) y at hw
  exact sub_eq_iff_eq_add.mp hw

theorem variational_resolvent (q : FormCompletion d) (y : E)
    (hform : ∀ w : FormCompletion d,
      completedEnergyForm d w q = inner ℂ (completedInclusion d w) y) :
    resolvent d (y + ((1 - d.level : ℝ) : ℂ) • completedInclusion d q) =
      completedInclusion d q := by
  change completedInclusion d ((completedInclusion d).adjoint
    (y + ((1 - d.level : ℝ) : ℂ) • completedInclusion d q)) = _
  rw [← variational_form_vector d q y hform]

theorem variational_mem_represented (q : FormCompletion d) (y : E)
    (hform : ∀ w : FormCompletion d,
      completedEnergyForm d w q = inner ℂ (completedInclusion d w) y) :
    completedInclusion d q ∈ (represented d hd).domain :=
  ⟨y + ((1 - d.level : ℝ) : ℂ) • completedInclusion d q,
    variational_resolvent d q y hform⟩

theorem variational_represented_action (q : FormCompletion d) (y : E)
    (hform : ∀ w : FormCompletion d,
      completedEnergyForm d w q = inner ℂ (completedInclusion d w) y) :
    represented d hd ⟨completedInclusion d q,
      variational_mem_represented d hd q y hform⟩ = y := by
  have he : shifted d hd ⟨completedInclusion d q,
      variational_mem_represented d hd q y hform⟩ =
      y + ((1 - d.level : ℝ) : ℂ) • completedInclusion d q := by
    apply resolvent_injective d hd
    rw [shifted_forward, variational_resolvent d q y hform]
  rw [represented_apply, he, add_sub_cancel_right]

theorem represented_graph_iff (x y : E) :
    (∃ hx : x ∈ (represented d hd).domain,
      represented d hd ⟨x, hx⟩ = y) ↔
    ∃ q : FormCompletion d, completedInclusion d q = x ∧
      ∀ w : FormCompletion d,
        completedEnergyForm d w q = inner ℂ (completedInclusion d w) y := by
  constructor
  · rintro ⟨hx, hxy⟩
    refine ⟨operatorFormVector d hd ⟨x, hx⟩,
      operatorFormVector_inclusion d hd ⟨x, hx⟩, ?_⟩
    intro w
    rw [completedEnergyForm_operator_test, hxy]
  · rintro ⟨q, hqx, hform⟩
    subst x
    exact ⟨variational_mem_represented d hd q y hform,
      variational_represented_action d hd q y hform⟩

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeSemiboundedFormCharacterization
