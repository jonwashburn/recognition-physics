import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

open scoped InnerProductSpace

noncomputable def unitAt (b : Fin 8) : EuclideanSpace ℂ (Fin 8) := EuclideanSpace.single b 1

def PostsNothingAt (b : Fin 8) (U : EuclideanSpace ℂ (Fin 8) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 8)) : Prop :=
  U (unitAt b) = unitAt b

theorem coord_eq_inner (b : Fin 8) (x : EuclideanSpace ℂ (Fin 8)) : x b = ⟪unitAt b, x⟫_ℂ := by
  simp [unitAt, EuclideanSpace.inner_single_left]

theorem inner_unitAt_self (b : Fin 8) : ⟪unitAt b, unitAt b⟫_ℂ = 1 := by
  rw [← coord_eq_inner]
  simp [unitAt]

theorem postsNothingAt_coord {b : Fin 8} {U : EuclideanSpace ℂ (Fin 8) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 8)}
    (hU : PostsNothingAt b U) (x : EuclideanSpace ℂ (Fin 8)) : U x b = x b := by
  calc U x b = ⟪unitAt b, U x⟫_ℂ := coord_eq_inner b (U x)
    _ = ⟪U (unitAt b), U x⟫_ℂ := by rw [hU]
    _ = ⟪unitAt b, x⟫_ℂ := LinearIsometryEquiv.inner_map_map U _ _
    _ = x b := (coord_eq_inner b x).symm

noncomputable def offAt (b : Fin 8) (x : EuclideanSpace ℂ (Fin 8)) : EuclideanSpace ℂ (Fin 8) := x - (x b) • unitAt b

theorem inner_unitAt_offAt (b : Fin 8) (x : EuclideanSpace ℂ (Fin 8)) : ⟪unitAt b, offAt b x⟫_ℂ = 0 := by
  unfold offAt
  rw [inner_sub_right, inner_smul_right, inner_unitAt_self, ← coord_eq_inner]
  ring

theorem offAt_decomp (b : Fin 8) (x : EuclideanSpace ℂ (Fin 8)) : x = (x b) • unitAt b + offAt b x := by
  unfold offAt
  abel

theorem norm_offAt_sq (b : Fin 8) (x : EuclideanSpace ℂ (Fin 8)) : ‖offAt b x‖ ^ 2 = ‖x‖ ^ 2 - ‖x b‖ ^ 2 := by
  have h0 : ⟪(x b) • unitAt b, offAt b x⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_unitAt_offAt, mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h0
  rw [← offAt_decomp] at hp
  have hn : ‖(x b) • unitAt b‖ = ‖x b‖ := by
    rw [norm_smul]
    simp [unitAt]
  rw [hn] at hp
  nlinarith [hp]

theorem exists_other (b : Fin 8) : ∃ c : Fin 8, c ≠ b := by
  by_cases h : b = 0
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨0, fun e => h e.symm⟩

theorem exists_basis_through (b c : Fin 8) (hcb : c ≠ b) (u : EuclideanSpace ℂ (Fin 8)) (hu : ⟪unitAt b, u⟫_ℂ = 0)
    (hs : ‖u‖ ≠ 0) : ∃ B : OrthonormalBasis (Fin 8) ℂ (EuclideanSpace ℂ (Fin 8)),
      B b = unitAt b ∧ B c = ((‖u‖ : ℂ)⁻¹) • u := by
  classical
  let S : Set (Fin 8) := {b, c}
  let f : Fin 8 → EuclideanSpace ℂ (Fin 8) := fun i => if i = b then unitAt b else ((‖u‖ : ℂ)⁻¹) • u
  have hsC : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hs
  have huu : ⟪((‖u‖ : ℂ)⁻¹) • u, ((‖u‖ : ℂ)⁻¹) • u⟫_ℂ = 1 := by
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
    rw [map_inv₀, Complex.conj_ofReal]
    field_simp
    all_goals (first | rfl | norm_cast | simp)
  have hue : ⟪unitAt b, ((‖u‖ : ℂ)⁻¹) • u⟫_ℂ = 0 := by
    rw [inner_smul_right, hu, mul_zero]
  have heu : ⟪((‖u‖ : ℂ)⁻¹) • u, unitAt b⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hue, map_zero]
  have hf : Orthonormal ℂ (S.restrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = b ∨ i.val = c := by simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using i.property
    have hj : j.val = b ∨ j.val = c := by simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using j.property
    change ⟪f i.val, f j.val⟫_ℂ = if i = j then 1 else 0
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp only [f, hi, hj, if_true, if_pos hij, inner_unitAt_self]
    · have hij : i ≠ j := fun e => hcb (hj.symm.trans ((congrArg Subtype.val e).symm.trans hi))
      simp only [f, hi, hj, if_true, if_neg hcb, if_neg hij, hue]
    · have hij : i ≠ j := fun e => hcb (hi.symm.trans ((congrArg Subtype.val e).trans hj))
      simp only [f, hi, hj, if_true, if_neg hcb, if_neg hij, heu]
    · have hij : i = j := Subtype.ext (hi.trans hj.symm)
      simp only [f, hi, hj, if_neg hcb, if_pos hij, huu]
  obtain ⟨B, hB⟩ := hf.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin 8)) = Fintype.card (Fin 8))
  refine ⟨B, ?_, ?_⟩
  · rw [hB b (by simp [S])]
    simp [f]
  · rw [hB c (by simp [S])]
    simp [f, hcb]

theorem step_reach (b : Fin 8) (x y : EuclideanSpace ℂ (Fin 8)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hb : x b = y b) :
    ∃ U : EuclideanSpace ℂ (Fin 8) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 8), PostsNothingAt b U ∧ U x = y := by
  have hsq : ‖offAt b x‖ ^ 2 = ‖offAt b y‖ ^ 2 := by
    rw [norm_offAt_sq, norm_offAt_sq, hx, hy, hb]
  have hn : ‖offAt b x‖ = ‖offAt b y‖ := by
    have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    exact this
  by_cases hs : ‖offAt b x‖ = 0
  · have hu : offAt b x = 0 := norm_eq_zero.mp hs
    have hv : offAt b y = 0 := norm_eq_zero.mp (hn ▸ hs)
    refine ⟨LinearIsometryEquiv.refl ℂ _, rfl, ?_⟩
    show x = y
    rw [offAt_decomp b x, offAt_decomp b y, hu, hv, hb]
  · obtain ⟨c, hcb⟩ := exists_other b
    have hs' : ‖offAt b y‖ ≠ 0 := hn ▸ hs
    obtain ⟨B1, hB1b, hB1c⟩ := exists_basis_through b c hcb (offAt b x) (inner_unitAt_offAt b x) hs
    obtain ⟨B2, hB2b, hB2c⟩ := exists_basis_through b c hcb (offAt b y) (inner_unitAt_offAt b y) hs'
    let U := B1.equiv B2 (Equiv.refl (Fin 8))
    have hUb : U (unitAt b) = unitAt b := by
      calc U (unitAt b) = U (B1 b) := by rw [hB1b]
        _ = B2 b := by rw [OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply]
        _ = unitAt b := hB2b
    have hsC : (‖offAt b x‖ : ℂ) ≠ 0 := by exact_mod_cast hs
    have hUu : U (offAt b x) = offAt b y := by
      have e1 : offAt b x = (‖offAt b x‖ : ℂ) • B1 c := by
        rw [hB1c, smul_smul, mul_inv_cancel₀ hsC, one_smul]
      have e2 : offAt b y = (‖offAt b x‖ : ℂ) • B2 c := by
        rw [hB2c, smul_smul, hn, mul_inv_cancel₀ (by exact_mod_cast hs'), one_smul]
      rw [e1, LinearIsometryEquiv.map_smul, OrthonormalBasis.equiv_apply_basis, Equiv.refl_apply, ← e2]
    refine ⟨U, hUb, ?_⟩
    rw [offAt_decomp b x, LinearIsometryEquiv.map_add, LinearIsometryEquiv.map_smul, hUb, hUu, hb, ← offAt_decomp b y]

end RecognitionPhysics.Derivation.Quantum.OpenPosting
