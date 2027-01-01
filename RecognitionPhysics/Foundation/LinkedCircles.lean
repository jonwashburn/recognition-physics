import RecognitionPhysics.Forcing.ThreeDimensions

namespace RecognitionPhysics.Foundation.LinkedCircles

open CategoryTheory CategoryTheory.Limits RecognitionPhysics.Forcing.ThreeDimensions

noncomputable section

def H₁ : TopCat.{0} ⥤ ModuleCat ℤ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ ℤ)

def outside {D : ℕ} (f : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} D)) : TopCat.{0} :=
  TopCat.of {p : TopCat.sphere.{0} D // p ∉ Set.range f}

def ambient {D : ℕ} (f : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} D))
    (g : C(TopCat.sphere.{0} 1, outside f)) : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} D) :=
  ⟨fun x => (g x).1, continuous_subtype_val.comp g.continuous⟩

def induced {D : ℕ} (f : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} D))
    (g : C(TopCat.sphere.{0} 1, outside f)) :
    H₁.obj (TopCat.sphere.{0} 1) ⟶ linkingComplementH1 D f :=
  H₁.map (TopCat.ofHom g)

def HasLinkedPair (D : ℕ) : Prop :=
  ∃ (f : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} D))
    (g : C(TopCat.sphere.{0} 1, outside f)),
    Topology.IsEmbedding f ∧ Topology.IsEmbedding (ambient f g) ∧
    Disjoint (Set.range f) (Set.range (ambient f g)) ∧ induced f g ≠ 0

theorem disjoint_ranges {D : ℕ} (f : C(TopCat.sphere.{0} 1, TopCat.sphere.{0} D))
    (g : C(TopCat.sphere.{0} 1, outside f)) :
    Disjoint (Set.range f) (Set.range (ambient f g)) := by
  rw [Set.disjoint_left]
  rintro _ hp ⟨x, rfl⟩
  exact (g x).2 hp

theorem pair_detects {D : ℕ} (h : HasLinkedPair D) : DetectsNontrivialLinking D := by
  obtain ⟨f, g, hf, _, _, hm⟩ := h
  exact ⟨f, hf, fun hz => hm (hz.eq_zero_of_tgt _)⟩

theorem second_embedding : Topology.IsEmbedding (ambient unknot core) := by
  apply (Continuous.isClosedEmbedding (ambient unknot core).continuous _).isEmbedding
  intro x y he
  have hc : core x = core y := Subtype.ext he
  exact (retract_core x).symm.trans ((congrArg retractToCore hc).trans (retract_core y))

theorem core_split :
    induced unknot core ≫ H₁.map (TopCat.ofHom retractToCore) =
      𝟙 (H₁.obj (TopCat.sphere.{0} 1)) := by
  have h : TopCat.ofHom core ≫ TopCat.ofHom retractToCore =
      𝟙 (TopCat.sphere.{0} 1) := by
    ext x
    exact retract_core x
  unfold induced
  rw [← H₁.map_comp, h, H₁.map_id]

theorem core_nonzero : induced unknot core ≠ 0 := by
  intro hz
  have hid : 𝟙 (H₁.obj (TopCat.sphere.{0} 1)) = 0 := by
    rw [← core_split, hz, zero_comp]
  have hzero : IsZero (H₁.obj (TopCat.sphere.{0} 1)) := (IsZero.iff_id_eq_zero _).mpr hid
  obtain ⟨e⟩ := CircleHomology.circle_H1_iso_int
  have hint : IsZero (ModuleCat.of ℤ ℤ) := hzero.of_iso e.symm
  have hs : Subsingleton ℤ := ModuleCat.isZero_of_iff_subsingleton.mp hint
  exact one_ne_zero (hs.elim (1 : ℤ) 0)

theorem three_has_pair : HasLinkedPair 3 :=
  ⟨unknot, core, unknot_isEmbedding, second_embedding, disjoint_ranges unknot core, core_nonzero⟩

theorem pair_iff_detector (D : ℕ) : HasLinkedPair D ↔ DetectsNontrivialLinking D := by
  refine ⟨pair_detects, ?_⟩
  intro h
  rw [linking_forces_three D h]
  exact three_has_pair

theorem pair_iff_three (D : ℕ) : HasLinkedPair D ↔ D = 3 :=
  (pair_iff_detector D).trans (linking_iff_three D)

end

end RecognitionPhysics.Foundation.LinkedCircles
