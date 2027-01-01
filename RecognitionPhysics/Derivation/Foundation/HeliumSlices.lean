import RecognitionPhysics.Derivation.Foundation.HylleraasSix

namespace RecognitionPhysics.Derivation.Foundation.HeliumSlices

open MeasureTheory Set AtomicForms HylleraasSix

noncomputable section

def join (x y : Space 3) : Space 6 := WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp y))

theorem join_apply_left (x y : Space 3) (j : Fin 3) : join x y (Fin.castAdd 3 j) = x j :=
  Fin.append_left _ _ _

theorem join_apply_right (x y : Space 3) (j : Fin 3) : join x y (Fin.natAdd 3 j) = y j :=
  Fin.append_right _ _ _

theorem pos1_join (x y : Space 3) : pos1 (join x y) = x := by
  ext i; exact join_apply_left x y i

theorem pos2_join (x y : Space 3) : pos2 (join x y) = y := by
  ext i; exact join_apply_right x y i

theorem fin6_split (i : Fin 6) : (∃ j : Fin 3, i = Fin.castAdd 3 j) ∨ ∃ j : Fin 3, i = Fin.natAdd 3 j :=
  Fin.addCases (m := 3) (n := 3)
    (motive := fun k => (∃ j : Fin 3, k = Fin.castAdd 3 j) ∨ ∃ j : Fin 3, k = Fin.natAdd 3 j)
    (fun j => Or.inl ⟨j, rfl⟩) (fun j => Or.inr ⟨j, rfl⟩) i

theorem join_pos (z : Space 6) : join (pos1 z) (pos2 z) = z := by
  ext i
  rcases fin6_split i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [join_apply_left]; rfl
  · rw [join_apply_right]; rfl

def emb1 : Space 3 →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => join x 0
      map_add' := fun x x' => by
        ext i
        rcases fin6_split i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
          simp only [PiLp.add_apply, join_apply_left, join_apply_right] <;> simp
      map_smul' := fun r x => by
        ext i
        rcases fin6_split i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
          simp only [PiLp.smul_apply, RingHom.id_apply, join_apply_left, join_apply_right] <;> simp }

def emb2 : Space 3 →L[ℝ] Space 6 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => join 0 y
      map_add' := fun y y' => by
        ext i
        rcases fin6_split i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
          simp only [PiLp.add_apply, join_apply_left, join_apply_right] <;> simp
      map_smul' := fun r y => by
        ext i
        rcases fin6_split i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
          simp only [PiLp.smul_apply, RingHom.id_apply, join_apply_left, join_apply_right] <;> simp }

theorem emb1_apply (x : Space 3) : emb1 x = join x 0 := rfl

theorem emb2_apply (y : Space 3) : emb2 y = join 0 y := rfl

theorem join_eq (x y : Space 3) : join x y = emb1 x + emb2 y := by
  ext i
  rw [emb1_apply, emb2_apply, PiLp.add_apply]
  rcases fin6_split i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp only [join_apply_left, join_apply_right] <;> simp

theorem castAdd_ne_natAdd (i j : Fin 3) : Fin.castAdd 3 i ≠ Fin.natAdd 3 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem emb1_single (i : Fin 3) :
    emb1 (EuclideanSpace.single i 1) = EuclideanSpace.single (Fin.castAdd 3 i) 1 := by
  ext k
  rw [emb1_apply]
  rcases fin6_split k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [join_apply_left, EuclideanSpace.single_apply, EuclideanSpace.single_apply]
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (Fin.castAdd_inj.mp h'))]
  · rw [join_apply_right, EuclideanSpace.single_apply, if_neg (fun h => castAdd_ne_natAdd i j h.symm)]
    rfl

theorem emb2_single (i : Fin 3) :
    emb2 (EuclideanSpace.single i 1) = EuclideanSpace.single (Fin.natAdd 3 i) 1 := by
  ext k
  rw [emb2_apply]
  rcases fin6_split k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [join_apply_left, EuclideanSpace.single_apply, if_neg (fun h => castAdd_ne_natAdd j i h)]
    rfl
  · rw [join_apply_right, EuclideanSpace.single_apply, EuclideanSpace.single_apply]
    by_cases h : j = i
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (Fin.ext (by have := congrArg Fin.val h'; simpa using this)))]

def kin1 (Φ : Space 6 → ℝ) (z : Space 6) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ Φ z (EuclideanSpace.single (Fin.castAdd 3 i) 1)) ^ 2

def kin2 (Φ : Space 6 → ℝ) (z : Space 6) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ Φ z (EuclideanSpace.single (Fin.natAdd 3 i) 1)) ^ 2

theorem kin_split (Φ : Space 6 → ℝ) (z : Space 6) :
    kineticDensity Φ z = kin1 Φ z + kin2 Φ z := by
  unfold kineticDensity kin1 kin2
  exact Fin.sum_univ_add (fun i : Fin (3 + 3) => (fderiv ℝ Φ z (EuclideanSpace.single i 1)) ^ 2)

theorem kin_slice1 (Φ : Space 6 → ℝ) (x y : Space 3) (hd : DifferentiableAt ℝ Φ (join x y)) :
    kineticDensity (fun x' => Φ (join x' y)) x = kin1 Φ (join x y) := by
  have hl : HasFDerivAt (fun x' : Space 3 => join x' y) emb1 x := by
    have : (fun x' : Space 3 => join x' y) = fun x' => emb1 x' + emb2 y := funext fun x' => join_eq x' y
    rw [this]; exact emb1.hasFDerivAt.add_const _
  have hc := hd.hasFDerivAt.comp x hl
  unfold kineticDensity kin1
  rw [show (fun x' => Φ (join x' y)) = Φ ∘ fun x' => join x' y from rfl, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, emb1_single]

theorem kin_slice2 (Φ : Space 6 → ℝ) (x y : Space 3) (hd : DifferentiableAt ℝ Φ (join x y)) :
    kineticDensity (fun y' => Φ (join x y')) y = kin2 Φ (join x y) := by
  have hl : HasFDerivAt (fun y' : Space 3 => join x y') emb2 y := by
    have : (fun y' : Space 3 => join x y') = fun y' => emb1 x + emb2 y' := funext fun y' => join_eq x y'
    rw [this]; exact emb2.hasFDerivAt.const_add _
  have hc := hd.hasFDerivAt.comp y hl
  unfold kineticDensity kin2
  rw [show (fun y' => Φ (join x y')) = Φ ∘ fun y' => join x y' from rfl, hc.fderiv]
  simp only [ContinuousLinearMap.comp_apply, emb2_single]

theorem join_continuous : Continuous fun p : Space 3 × Space 3 => join p.1 p.2 := by
  have : (fun p : Space 3 × Space 3 => join p.1 p.2) = fun p => emb1 p.1 + emb2 p.2 :=
    funext fun p => join_eq p.1 p.2
  rw [this]; fun_prop

def joinEquiv : (Space 3 × Space 3) ≃ᵐ Space 6 where
  toFun p := join p.1 p.2
  invFun z := (pos1 z, pos2 z)
  left_inv p := by simp [pos1_join, pos2_join]
  right_inv z := join_pos z
  measurable_toFun := join_continuous.measurable
  measurable_invFun := split_measurePreserving.measurable

theorem joinEquiv_apply (p : Space 3 × Space 3) : joinEquiv p = join p.1 p.2 := rfl

theorem joinEquiv_mp : MeasurePreserving joinEquiv := by
  have h : MeasurePreserving joinEquiv.symm := split_measurePreserving
  simpa using h.symm

theorem integral_join (F : Space 6 → ℝ) : ∫ z, F z = ∫ p : Space 3 × Space 3, F (join p.1 p.2) :=
  (joinEquiv_mp.integral_comp' F).symm

theorem integrable_join {F : Space 6 → ℝ} (h : Integrable F) :
    Integrable fun p : Space 3 × Space 3 => F (join p.1 p.2) :=
  (joinEquiv_mp.integrable_comp_emb joinEquiv.measurableEmbedding).mpr h

theorem ae_join {P : Space 6 → Prop} (h : ∀ᵐ z, P z) : ∀ᵐ p : Space 3 × Space 3, P (join p.1 p.2) :=
  joinEquiv_mp.quasiMeasurePreserving.ae h

theorem norm_emb1 (v : Space 3) : ‖emb1 v‖ = ‖v‖ := by
  rw [emb1_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_add (fun i : Fin (3 + 3) => ‖(join v 0) i‖ ^ 2)]
  simp only [join_apply_left, join_apply_right]
  simp

theorem norm_emb2 (v : Space 3) : ‖emb2 v‖ = ‖v‖ := by
  rw [emb2_apply, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  rw [Fin.sum_univ_add (fun i : Fin (3 + 3) => ‖(join 0 v) i‖ ^ 2)]
  simp only [join_apply_left, join_apply_right]
  simp

theorem isometry_slice1 (y : Space 3) : Isometry fun x : Space 3 => join x y := by
  refine Isometry.of_dist_eq fun x x' => ?_
  rw [dist_eq_norm, dist_eq_norm, join_eq, join_eq, add_sub_add_right_eq_sub, ← map_sub, norm_emb1]

theorem isometry_slice2 (x : Space 3) : Isometry fun y : Space 3 => join x y := by
  refine Isometry.of_dist_eq fun y y' => ?_
  rw [dist_eq_norm, dist_eq_norm, join_eq, join_eq, add_sub_add_left_eq_sub, ← map_sub, norm_emb2]

theorem slice1_admissible (Φ : Space 6 → ℝ) (hΦ : Admissible Φ) (y : Space 3)
    (hne : ∃ x, Φ (join x y) ≠ 0) : Admissible fun x => Φ (join x y) := by
  obtain ⟨⟨C, hC⟩, hs, _⟩ := hΦ
  refine ⟨⟨C * 1, hC.comp (isometry_slice1 y).lipschitz⟩, ?_, hne⟩
  exact hs.comp_isClosedEmbedding (isometry_slice1 y).isClosedEmbedding

theorem slice2_admissible (Φ : Space 6 → ℝ) (hΦ : Admissible Φ) (x : Space 3)
    (hne : ∃ y, Φ (join x y) ≠ 0) : Admissible fun y => Φ (join x y) := by
  obtain ⟨⟨C, hC⟩, hs, _⟩ := hΦ
  refine ⟨⟨C * 1, hC.comp (isometry_slice2 x).lipschitz⟩, ?_, hne⟩
  exact hs.comp_isClosedEmbedding (isometry_slice2 x).isClosedEmbedding

end

end RecognitionPhysics.Derivation.Foundation.HeliumSlices
