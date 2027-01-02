import RecognitionPhysics.Derivation.ConstantsOfNature.FullTableSelection

/-! A comparison law for arbitrary admitted worlds. It uses a common
log-linear response and a specified weighted endpoint, without requiring
the worlds to allow independent changes of the blocks. -/

noncomputable section

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

open RecognitionPhysics.Derivation.Constants
open RecognitionPhysics.ConstantsOfNature.NeutrinoReadout
open UnitTable UnitEquivalence ParameterContrast JointFeasibility
open NeutrinoWeightTotal

/-- Two signed differences suffice together with any one sensitive row. -/
def massData (w : Weights) (s : SquaredSpectrum) : ℝ × ℝ × ℝ :=
  (gap s 1 0, gap s 2 0, endpointSquared w s)

theorem massData_injective {w : Weights} (hw : total w ≠ 0) :
    Function.Injective (massData w) := by
  intro s t h
  simp only [massData, Prod.mk.injEq] at h
  have he : s = shift t (s 0 - t 0) := by
    funext i
    obtain ⟨ha, hb, _⟩ := h
    unfold gap at ha hb
    unfold shift
    have h0 : s 0 = t 0 + (s 0 - t 0) := by ring
    have h1 : s 1 = t 1 + (s 0 - t 0) := by linarith only [ha]
    have h2 : s 2 = t 2 + (s 0 - t 0) := by linarith only [hb]
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hz := h.2.2
  rw [he, endpoint_shift_total] at hz
  have hp : total w * (s 0 - t 0) = 0 := by linarith only [hz]
  have hd : s 0 - t 0 = 0 := (mul_eq_zero.mp hp).resolve_left hw
  rw [hd] at he
  exact he.trans (funext fun i => add_zero (t i))

variable {I B : Type} [Fintype I] [Fintype B]

theorem sm_pair_iff {D : I → B → ℤ} {A : I → SMParameter → ℤ}
    {r u v : Positive I} {p q : SMTable}
    (hsep : ∀ j, ∃ z, Extracts D A j z)
    (hp : Fits D A r u p) (hq : Fits D A r v q) :
    p = q ↔ Equivalent D u v := by
  constructor
  · rintro rfl
    exact same_orbit hp hq
  · intro he
    funext j
    obtain ⟨z, hz⟩ := hsep j
    rw [recover hz hp, recover hz hq, (equivalent_iff_all D u v).mp he z hz.1]

/-- Agreement modulo the units on the response data, together with the
neutrino entries that are actually active in this branch. -/
def agree (D : I → B → ℤ) (w : Weights) (u v : Positive I)
    (x y : ConstantsReadout) : Prop :=
  Equivalent D u v ∧ massData w (spectrum x) = massData w (spectrum y) ∧
    mixing x = mixing y ∧ tagged x = tagged y

theorem pair_iff_agree {D : I → B → ℤ} {A : I → SMParameter → ℤ}
    {r u v : Positive I} {w : Weights} {x y : ConstantsReadout}
    (hsep : ∀ j, ∃ z, Extracts D A j z) (hw : total w ≠ 0)
    (hx : Fits D A r u x.sm) (hy : Fits D A r v y.sm) :
    x = y ↔ agree D w u v x y := by
  rw [eq_by_parts, sm_pair_iff hsep hx hy, agree, (massData_injective hw).eq_iff]

/-- A finite comparison criterion for any supplied family. The endpoints,
mixing entries and tagged phases are evaluated from its supplied readout. -/
theorem family_selection (D : I → B → ℤ) :
    ∃ Z : I → I → ℤ, (∀ i, Balanced D (Z i)) ∧
      ∀ {W : Type*} (P : W → Prop) (x : W → ConstantsReadout) (obs : W → Positive I)
        (A : I → SMParameter → ℤ) (r : Positive I) (w : Weights),
        (∀ t, P t → Fits D A r (obs t) (x t).sm) →
        (∀ j, ∃ z, Extracts D A j z) → total w ≠ 0 →
        (FullConstantsSelection P x ↔
          (∃ t, P t) ∧ ∀ t u, P t → P u →
            (∀ i, monomial (Z i) (obs t) = monomial (Z i) (obs u)) ∧
            massData w (spectrum (x t)) = massData w (spectrum (x u)) ∧
            mixing (x t) = mixing (x u) ∧ tagged (x t) = tagged (x u)) := by
  obtain ⟨Z, hz, he⟩ := finite_classification D
  refine ⟨Z, hz, ?_⟩
  intro W P x obs A r w hfit hsep hw
  rw [full_selection_iff_agreement]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro t
  apply forall_congr'
  intro u
  apply forall_congr'
  intro ht
  apply forall_congr'
  intro hu
  rw [pair_iff_agree hsep hw (hfit t ht) (hfit u hu), agree, he]

end RecognitionPhysics.Derivation.ConstantsOfNature.ParameterObservables

end
