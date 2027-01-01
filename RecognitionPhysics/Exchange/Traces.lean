import Mathlib

/-!
# Simultaneous unitary conjugacy in dimension two

We use the complex trace divided by two. Products of up to three letters
determine a family up to a single unitary conjugation. Each letter can be a
matrix or its adjoint. Indices can repeat and the index type can be infinite.

The proof uses the real vector space of traceless Hermitian matrices.
Products of two detect inner products, and products of three detect the
orientation of triples.
-/

open Matrix Complex

namespace RecognitionPhysics.Exchange.Traces

noncomputable section

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Coordinates for Hermitian matrices. The diagonal entries are `t + z` and `t - z`. -/
def herm (t x y z : ℝ) : Mat2 :=
  !![((t + z : ℝ) : ℂ), (x : ℂ) - (y : ℂ) * I;
     (x : ℂ) + (y : ℂ) * I, ((t - z : ℝ) : ℂ)]

theorem herm_isHermitian (t x y z : ℝ) : (herm t x y z)ᴴ = herm t x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm, Matrix.conjTranspose_apply, sub_eq_add_neg]

theorem trace_herm (t x y z : ℝ) : (herm t x y z).trace = ((2 * t : ℝ) : ℂ) := by
  simp only [herm, Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Traceless Hermitian matrix with coordinates `v`. -/
def tracelessPart (v : E3) : Mat2 := herm 0 (v 0) (v 1) (v 2)

theorem herm_split (t : ℝ) (v : E3) : herm t (v 0) (v 1) (v 2) = ((t : ℝ) : ℂ) • (1 : Mat2) + tracelessPart v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm, tracelessPart, sub_eq_add_neg]

theorem tracelessPart_hermitian (v : E3) : (tracelessPart v)ᴴ = tracelessPart v := herm_isHermitian _ _ _ _

theorem tracelessPart_smul (c : ℝ) (v : E3) : tracelessPart (c • v) = ((c : ℝ) : ℂ) • tracelessPart v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm, tracelessPart] <;> ring

theorem tracelessPart_sub (v w : E3) : tracelessPart (v - w) = tracelessPart v - tracelessPart w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [herm, tracelessPart] <;> ring

theorem inner_e3 (v w : E3) : inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem tracelessPart_sandwich (v w : E3) :
    tracelessPart v * tracelessPart w * tracelessPart v = ((2 * inner ℝ v w : ℝ) : ℂ) • tracelessPart v - ((inner ℝ v v : ℝ) : ℂ) • tracelessPart w := by
  rw [inner_e3, inner_e3]
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, hI]; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm, tracelessPart, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp only [hI, hI3] <;> ring_nf

theorem tracelessPart_sq (v : E3) : tracelessPart v * tracelessPart v = ((inner ℝ v v : ℝ) : ℂ) • (1 : Mat2) := by
  rw [inner_e3]
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [herm, tracelessPart, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp only [hI] <;> ring_nf


/-- Reflection across the plane normal to `v` acts by the negative of a unitary conjugation. -/
theorem reflection_conjugation (v : E3) (hv : v ≠ 0) :
    ∃ U : Mat2, Uᴴ * U = 1 ∧
      ∀ w : E3, tracelessPart ((ℝ ∙ v)ᗮ.reflection w) = -(U * tracelessPart w * Uᴴ) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hvv : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hnC : ((‖v‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • tracelessPart v, ?_, fun w => ?_⟩
  · rw [Matrix.conjTranspose_smul, tracelessPart_hermitian, Matrix.smul_mul, Matrix.mul_smul, tracelessPart_sq, hvv]
    simp only [smul_smul, Complex.star_def, Complex.conj_ofReal]
    rw [show ((‖v‖⁻¹ : ℝ) : ℂ) * (((‖v‖⁻¹ : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) = 1 by
      push_cast; field_simp, one_smul]
  · have hr : (ℝ ∙ v)ᗮ.reflection w = w - (2 * inner ℝ v w / ‖v‖ ^ 2) • v := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [two_nsmul, ← add_smul, neg_sub]
      congr 2
      ring
    rw [hr, tracelessPart_sub, tracelessPart_smul, Matrix.conjTranspose_smul, tracelessPart_hermitian, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, tracelessPart_sandwich, hvv]
    simp only [smul_smul, smul_sub, Complex.star_def, Complex.conj_ofReal]
    rw [show ((‖v‖⁻¹ : ℝ) : ℂ) * (((‖v‖⁻¹ : ℝ) : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) = 1 by
        push_cast; field_simp,
      show ((‖v‖⁻¹ : ℝ) : ℂ) * (((‖v‖⁻¹ : ℝ) : ℂ) * ((2 * inner ℝ v w : ℝ) : ℂ))
        = ((2 * inner ℝ v w / ‖v‖ ^ 2 : ℝ) : ℂ) by push_cast; field_simp, one_smul]
    abel

/-- Compose the reflections. Their parity is the determinant of the isometry. -/
theorem isometry_conjugation (φ : E3 ≃ₗᵢ[ℝ] E3) :
    ∃ (U : Mat2) (s : ℝ), Uᴴ * U = 1 ∧ (s = 1 ∨ s = -1) ∧
      LinearMap.det (φ.toLinearEquiv : E3 →ₗ[ℝ] E3) = s ∧
      ∀ w : E3, tracelessPart (φ w) = ((s : ℝ) : ℂ) • (U * tracelessPart w * Uᴴ) := by
  obtain ⟨l, -, rfl⟩ := φ.reflections_generate_dim
  induction l with
  | nil => exact ⟨1, 1, by simp, Or.inl rfl, by simp; exact LinearMap.det_id, fun w => by simp⟩
  | cons v l ih =>
    obtain ⟨U, s, hU, hs, hdet, hact⟩ := ih
    by_cases hv : v = 0
    · have hr : (ℝ ∙ v)ᗮ.reflection = LinearIsometryEquiv.refl ℝ E3 := by
        ext1 x
        exact (Submodule.reflection_eq_self_iff _).mpr (by simp [hv])
      have hp : (List.map (fun v => (ℝ ∙ v)ᗮ.reflection) (v :: l)).prod =
          (List.map (fun v => (ℝ ∙ v)ᗮ.reflection) l).prod := by
        rw [List.map_cons, List.prod_cons, hr]; rfl
      rw [hp]
      exact ⟨U, s, hU, hs, hdet, hact⟩
    · obtain ⟨V, hV, hVact⟩ := reflection_conjugation v hv
      refine ⟨V * U, -s, ?_, ?_, ?_, fun w => ?_⟩
      · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul, hU]
      · rcases hs with rfl | rfl <;> simp
      · have hd := (ℝ ∙ v)ᗮ.det_reflection
        rw [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at hd
        rw [← hdet, show (-LinearMap.det _ : ℝ) = (-1) * _ from (neg_one_mul _).symm, ← hd, ← LinearMap.det_comp]
        congr 1
      · rw [List.map_cons, List.prod_cons, LinearIsometryEquiv.coe_mul, Function.comp_apply, hVact, hact]
        rw [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, Complex.ofReal_neg, neg_smul]
        simp only [Matrix.mul_assoc]


/-- Signed volume of the parallelepiped spanned by the three vectors. -/
def vol (a b c : E3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

theorem vol_eq_det (f : Fin 3 → E3) :
    vol (f 0) (f 1) (f 2) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det f := by
  rw [Module.Basis.det_apply, Matrix.det_fin_three]
  simp [vol, Module.Basis.toMatrix_apply]
  ring

theorem vol_map (φ : E3 →ₗ[ℝ] E3) (a b c : E3) : vol (φ a) (φ b) (φ c) = LinearMap.det φ * vol a b c := by
  have h1 := vol_eq_det ![φ a, φ b, φ c]
  have h2 := vol_eq_det ![a, b, c]
  have h3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_comp φ ![a, b, c]
  have h4 : (⇑φ ∘ ![a, b, c]) = ![φ a, φ b, φ c] := by
    funext i; fin_cases i <;> rfl
  rw [h4] at h3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
  rw [h1, h2, h3]

/-- Equal Gram matrices yield an isometry by extension from the spans. -/
theorem isometry_of_gram_eq {κ : Type*} (v v' : κ → E3) (h : ∀ i j, inner ℝ (v i) (v j) = inner ℝ (v' i) (v' j)) :
    ∃ φ : E3 ≃ₗᵢ[ℝ] E3, ∀ i, φ (v i) = v' i := by
  classical
  let A := Finsupp.linearCombination ℝ v
  let B := Finsupp.linearCombination ℝ v'
  have hin : ∀ c : κ →₀ ℝ, inner ℝ (A c) (A c) = inner ℝ (B c) (B c) := by
    intro c
    simp only [A, B, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, h]
  have hnorm : ∀ c, ‖A c‖ = ‖B c‖ := by
    intro c
    have := hin c
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have hker : LinearMap.ker A ≤ LinearMap.ker B := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [← norm_eq_zero, ← hnorm, hc, norm_zero]
  let g : LinearMap.range A →ₗ[ℝ] E3 := (LinearMap.ker A).liftQ B hker ∘ₗ A.quotKerEquivRange.symm.toLinearMap
  have hg : ∀ c, g ⟨A c, LinearMap.mem_range_self A c⟩ = B c := by
    intro c
    have : A.quotKerEquivRange.symm ⟨A c, LinearMap.mem_range_self A c⟩ = (LinearMap.ker A).mkQ c := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    exact Submodule.liftQ_apply _ _ _
  let gi : LinearMap.range A →ₗᵢ[ℝ] E3 := ⟨g, by
    rintro ⟨_, c, rfl⟩
    rw [hg]; exact (hnorm c).symm⟩
  refine ⟨gi.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  have h1 : v i = A (Finsupp.single i 1) := by simp [A]
  have h2 : v' i = B (Finsupp.single i 1) := by simp [B]
  have h3 := gi.extend_apply ⟨A (Finsupp.single i 1), LinearMap.mem_range_self A _⟩
  rw [LinearIsometry.coe_toLinearIsometryEquiv, h1, h2, ← hg]
  exact h3

/-- Equal Gram matrices and signed volumes give a single unitary for the family. -/
theorem unitary_of_gram_volume_eq {κ : Type*} (v v' : κ → E3)
    (h2 : ∀ i j, inner ℝ (v i) (v j) = inner ℝ (v' i) (v' j))
    (h3 : ∀ i j k, vol (v i) (v j) (v k) = vol (v' i) (v' j) (v' k)) :
    ∃ U : Mat2, Uᴴ * U = 1 ∧ ∀ i, tracelessPart (v' i) = U * tracelessPart (v i) * Uᴴ := by
  obtain ⟨φ, hφ⟩ := isometry_of_gram_eq v v' h2
  obtain ⟨U, s, hU, hs, hdet, hact⟩ := isometry_conjugation φ
  rcases hs with rfl | rfl
  · exact ⟨U, hU, fun i => by rw [← hφ, hact]; simp⟩
  · -- A negative determinant forces all triple volumes to vanish. Reflect across a plane containing the span.
    have hzero : ∀ i j k, vol (v i) (v j) (v k) = 0 := by
      intro i j k
      have := vol_map (φ.toLinearEquiv : E3 →ₗ[ℝ] E3) (v i) (v j) (v k)
      rw [hdet] at this
      simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, hφ] at this
      rw [← h3] at this
      linarith
    have hspan : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
      intro htop
      obtain ⟨b, hbv, hbspan, hbli⟩ := exists_linearIndependent ℝ (Set.range v)
      rw [htop] at hbspan
      let e : Module.Basis b ℝ E3 := Module.Basis.mk hbli (by rw [Subtype.range_coe]; exact hbspan.ge)
      haveI : Fintype b := FiniteDimensional.fintypeBasisIndex e
      have hcard : Fintype.card b = 3 := by
        rw [← Module.finrank_eq_card_basis e]; simp
      let e' := e.reindex (Fintype.equivFinOfCardEq hcard)
      have hne : (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det e' ≠ 0 :=
        ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.isUnit_det e').ne_zero
      rw [← vol_eq_det] at hne
      have hmem : ∀ m, ∃ i, v i = e' m := by
        intro m
        have : e' m = ((Fintype.equivFinOfCardEq hcard).symm m : E3) := by simp [e', e]
        rw [this]; exact hbv ((Fintype.equivFinOfCardEq hcard).symm m).2
      obtain ⟨i, hi⟩ := hmem 0
      obtain ⟨j, hj⟩ := hmem 1
      obtain ⟨k, hk⟩ := hmem 2
      rw [← hi, ← hj, ← hk] at hne
      exact hne (hzero i j k)
    obtain ⟨m, hm, hm0⟩ := (Submodule.ne_bot_iff _).mp
      (fun hb => hspan (Submodule.orthogonal_eq_bot_iff.mp hb) : (Submodule.span ℝ (Set.range v))ᗮ ≠ ⊥)
    obtain ⟨V, hV, hVact⟩ := reflection_conjugation m hm0
    refine ⟨U * V, ?_, fun i => ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul, hV]
    · have hfix : (ℝ ∙ m)ᗮ.reflection (v i) = v i := by
        rw [Submodule.reflection_eq_self_iff, Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact (Submodule.mem_orthogonal _ _).mp hm _ (Submodule.subset_span ⟨i, rfl⟩)
      have h1 : V * tracelessPart (v i) * Vᴴ = -tracelessPart (v i) := by
        have h := hVact (v i)
        rw [hfix] at h
        exact (neg_eq_iff_eq_neg.mpr h).symm
      calc tracelessPart (v' i) = -(U * tracelessPart (v i) * Uᴴ) := by rw [← hφ, hact]; simp
        _ = U * (V * tracelessPart (v i) * Vᴴ) * Uᴴ := by rw [h1]; simp
        _ = U * V * tracelessPart (v i) * (U * V)ᴴ := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- Normalized complex trace. -/
def halfTrace (M : Mat2) : ℂ := M.trace / 2

theorem halfTrace_conjugation {U : Mat2} (hU : Uᴴ * U = 1) (M : Mat2) : halfTrace (U * M * Uᴴ) = halfTrace M := by
  rw [halfTrace, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul, halfTrace]

theorem halfTrace_herm (t : ℝ) (v : E3) : halfTrace (herm t (v 0) (v 1) (v 2)) = t := by
  rw [halfTrace, trace_herm]; push_cast; ring

theorem halfTrace_herm_two (t s : ℝ) (v w : E3) :
    halfTrace (herm t (v 0) (v 1) (v 2) * herm s (w 0) (w 1) (w 2)) = ((t * s + inner ℝ v w : ℝ) : ℂ) := by
  rw [inner_e3]
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  simp [halfTrace, herm, Matrix.trace, Fin.sum_univ_two]
  ring_nf; simp only [hI]; ring

theorem halfTrace_herm_three (t s r : ℝ) (v w u : E3) :
    halfTrace (herm t (v 0) (v 1) (v 2) * herm s (w 0) (w 1) (w 2) * herm r (u 0) (u 1) (u 2)) =
      ((t * s * r + t * inner ℝ w u + s * inner ℝ v u + r * inner ℝ v w : ℝ) : ℂ) + ((vol v w u : ℝ) : ℂ) * I := by
  simp only [inner_e3]
  have hI : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  simp [halfTrace, herm, vol, Matrix.trace, Fin.sum_univ_two]
  ring_nf; simp only [hI]; ring

/-- The criterion for Hermitian families follows by comparing the scalar and vector parts. -/
theorem herm_family {κ : Type*} (t t' : κ → ℝ) (v v' : κ → E3)
    (h1 : ∀ i, halfTrace (herm (t i) (v i 0) (v i 1) (v i 2)) = halfTrace (herm (t' i) (v' i 0) (v' i 1) (v' i 2)))
    (h2 : ∀ i j, halfTrace (herm (t i) (v i 0) (v i 1) (v i 2) * herm (t j) (v j 0) (v j 1) (v j 2)) =
      halfTrace (herm (t' i) (v' i 0) (v' i 1) (v' i 2) * herm (t' j) (v' j 0) (v' j 1) (v' j 2)))
    (h3 : ∀ i j k, halfTrace (herm (t i) (v i 0) (v i 1) (v i 2) * herm (t j) (v j 0) (v j 1) (v j 2) *
        herm (t k) (v k 0) (v k 1) (v k 2)) =
      halfTrace (herm (t' i) (v' i 0) (v' i 1) (v' i 2) * herm (t' j) (v' j 0) (v' j 1) (v' j 2) *
        herm (t' k) (v' k 0) (v' k 1) (v' k 2))) :
    ∃ U : Mat2, Uᴴ * U = 1 ∧
      ∀ i, herm (t' i) (v' i 0) (v' i 1) (v' i 2) = U * herm (t i) (v i 0) (v i 1) (v i 2) * Uᴴ := by
  have e1 : ∀ i, t i = t' i := fun i => by
    have := h1 i; rw [halfTrace_herm, halfTrace_herm] at this; exact_mod_cast this
  have e2 : ∀ i j, inner ℝ (v i) (v j) = inner ℝ (v' i) (v' j) := fun i j => by
    have := h2 i j; rw [halfTrace_herm_two, halfTrace_herm_two, e1, e1] at this
    have h := Complex.ofReal_injective this; linarith
  have e3 : ∀ i j k, vol (v i) (v j) (v k) = vol (v' i) (v' j) (v' k) := fun i j k => by
    have := congrArg Complex.im (h3 i j k)
    rw [halfTrace_herm_three, halfTrace_herm_three] at this
    simpa using this
  obtain ⟨U, hU, h⟩ := unitary_of_gram_volume_eq v v' e2 e3
  refine ⟨U, hU, fun i => ?_⟩
  rw [herm_split, herm_split, h i, e1 i, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.mul_eq_one_comm.mp hU]

/-- Use `true` for the adjoint and `false` for the matrix itself. -/
def letter {ι : Type*} (M : ι → Mat2) (x : ι × Bool) : Mat2 := bif x.2 then (M x.1)ᴴ else M x.1

/-- The two Hermitian parts of a matrix. -/
def part {ι : Type*} (M : ι → Mat2) (x : ι × Bool) : Mat2 :=
  bif x.2 then (-(I / 2) : ℂ) • (M x.1 - (M x.1)ᴴ) else ((1 / 2 : ℝ) : ℂ) • (M x.1 + (M x.1)ᴴ)

theorem hermitian_is_herm (H : Mat2) (hH : Hᴴ = H) :
    ∃ (t : ℝ) (v : E3), H = herm t (v 0) (v 1) (v 2) := by
  have h00 := congrFun (congrFun hH 0) 0
  have h11 := congrFun (congrFun hH 1) 1
  have h01 := congrFun (congrFun hH 1) 0
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h00 h11 h01
  refine ⟨((H 0 0).re + (H 1 1).re) / 2, !₂[(H 1 0).re, (H 1 0).im, ((H 0 0).re - (H 1 1).re) / 2], ?_⟩
  have i0 : (H 0 0).im = 0 := Complex.conj_eq_iff_im.mp h00
  have i1 : (H 1 1).im = 0 := Complex.conj_eq_iff_im.mp h11
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [herm, i0, i1]
  · ring
  · rw [← h01]; simp
  · rw [← h01]; simp
  · ring

theorem part_hermitian {ι : Type*} (M : ι → Mat2) (x : ι × Bool) : (part M x)ᴴ = part M x := by
  rcases x with ⟨i, b⟩
  cases b
  · simp [part, Matrix.conjTranspose_smul, add_comm]
  · simp only [part, cond_true, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, map_neg, map_div₀, Complex.conj_I, map_ofNat]
    rw [← neg_sub (M i) ((M i)ᴴ), smul_neg, ← neg_smul]
    congr 1
    simp [neg_div]

theorem part_combine {ι : Type*} (M : ι → Mat2) (i : ι) : M i = part M (i, false) + I • part M (i, true) := by
  simp only [part, cond_true, cond_false, smul_smul]
  have h : (I * -(I / 2) : ℂ) = 1 / 2 := by
    have hI : I * I = -1 := Complex.I_mul_I
    linear_combination (-1 / 2 : ℂ) * hI
  rw [h, smul_add, smul_sub]
  push_cast
  rw [show (1 / 2 : ℂ) • M i + (1 / 2 : ℂ) • (M i)ᴴ + ((1 / 2 : ℂ) • M i - (1 / 2 : ℂ) • (M i)ᴴ) =
    ((1 / 2 : ℂ) + 1 / 2) • M i by rw [add_smul]; abel]
  norm_num

theorem part_letters {ι : Type*} (M : ι → Mat2) (x : ι × Bool) :
    part M x = (bif x.2 then (-(I / 2) : ℂ) else 1 / 2) • letter M (x.1, false) +
      (bif x.2 then (I / 2 : ℂ) else 1 / 2) • letter M (x.1, true) := by
  rcases x with ⟨i, b⟩
  cases b
  · simp [part, letter, smul_add]
  · simp [part, letter, sub_eq_add_neg]

/-- A common unitary exists exactly when all ordered products of one, two and three
letters have equal normalized trace in the two families. -/
theorem unitary_iff_traces {ι : Type*} (M M' : ι → Mat2) :
    (∃ U : Mat2, Uᴴ * U = 1 ∧ ∀ i, M' i = U * M i * Uᴴ) ↔
      (∀ x, halfTrace (letter M x) = halfTrace (letter M' x)) ∧
      (∀ x y, halfTrace (letter M x * letter M y) = halfTrace (letter M' x * letter M' y)) ∧
      (∀ x y z, halfTrace (letter M x * letter M y * letter M z) =
        halfTrace (letter M' x * letter M' y * letter M' z)) := by
  constructor
  · rintro ⟨U, hU, h⟩
    have hl : ∀ x, letter M' x = U * letter M x * Uᴴ := by
      rintro ⟨i, b⟩
      cases b
      · exact h i
      · simp [letter, h, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hm : ∀ P Q : Mat2, U * P * Uᴴ * (U * Q * Uᴴ) = U * (P * Q) * Uᴴ := by
      intro P Q
      calc _ = U * P * (Uᴴ * U) * Q * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_⟩
    · rw [hl, halfTrace_conjugation hU]
    · rw [hl, hl, hm, halfTrace_conjugation hU]
    · rw [hl, hl, hl, hm, hm, halfTrace_conjugation hU]
  · rintro ⟨h1, h2, h3⟩
    have radd : ∀ P Q : Mat2, halfTrace (P + Q) = halfTrace P + halfTrace Q := fun P Q => by
      simp [halfTrace, Matrix.trace_add, add_div]
    have rsmul : ∀ (c : ℂ) (P : Mat2), halfTrace (c • P) = c * halfTrace P := fun c P => by
      simp [halfTrace, Matrix.trace_smul, mul_div_assoc]
    choose t v hv using fun x => hermitian_is_herm (part M x) (part_hermitian M x)
    choose t' v' hv' using fun x => hermitian_is_herm (part M' x) (part_hermitian M' x)
    obtain ⟨U, hU, h⟩ := herm_family t t' v v'
      (fun x => by
        rw [← hv, ← hv', part_letters, part_letters]
        simp only [radd, rsmul, h1])
      (fun x y => by
        rw [← hv, ← hv, ← hv', ← hv', part_letters M x, part_letters M y, part_letters M' x, part_letters M' y]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, radd, rsmul, h2])
      (fun x y z => by
        rw [← hv, ← hv, ← hv, ← hv', ← hv', ← hv', part_letters M x, part_letters M y, part_letters M z,
          part_letters M' x, part_letters M' y, part_letters M' z]
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, radd, rsmul, h3])
    refine ⟨U, hU, fun i => ?_⟩
    rw [part_combine M' i, part_combine M i, hv', hv', h, h, ← hv, ← hv]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-! ## Comparing two matrices -/

/-- Squared Frobenius norm. -/
def frobeniusSq (A : Mat2) : ℝ :=
  normSq (A 0 0) + normSq (A 0 1) + normSq (A 1 0) + normSq (A 1 1)

theorem frobeniusSq_eq_trace (A : Mat2) : ((frobeniusSq A : ℝ) : ℂ) = (Aᴴ * A).trace := by
  simp only [frobeniusSq, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

theorem frobeniusSq_eq_zero {M : Mat2} (h : frobeniusSq M = 0) : M = 0 := by
  have h0 := normSq_nonneg (M 0 0)
  have h1 := normSq_nonneg (M 0 1)
  have h2 := normSq_nonneg (M 1 0)
  have h3 := normSq_nonneg (M 1 1)
  unfold frobeniusSq at h
  ext i j
  fin_cases i <;> fin_cases j <;> apply normSq_eq_zero.mp <;> refine le_antisymm ?_ (normSq_nonneg _) <;>
    simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- The two diagonal terms and the real part of a mixed trace determine the squared distance. -/
theorem distance_identity (P Q : Mat2) :
    frobeniusSq (P - Q) / 2 =
      (halfTrace (Pᴴ * P)).re + (halfTrace (Qᴴ * Q)).re - 2 * (halfTrace (Qᴴ * P)).re := by
  have h : ((frobeniusSq (P - Q) : ℝ) : ℂ) =
      ((P)ᴴ * P).trace + ((Q)ᴴ * Q).trace
        - (((Q)ᴴ * P).trace + star ((Q)ᴴ * P).trace) := by
    rw [frobeniusSq_eq_trace, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.trace_sub]
    ring
  have h' := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re] at h'
  simp only [halfTrace]
  rw [h']
  simp only [Complex.div_ofNat_re]
  ring

/-- For two unitary matrices the mixed trace alone tests equality. -/
theorem eq_iff_mixed_trace {P Q : Mat2} (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) :
    P = Q ↔ halfTrace (Qᴴ * P) = 1 := by
  have hone : halfTrace (1 : Mat2) = 1 := by simp [halfTrace]
  constructor
  · intro h
    rw [h, hQ, hone]
  · intro h
    have hdist := distance_identity P Q
    rw [hP, hQ, hone, h] at hdist
    norm_num at hdist
    exact sub_eq_zero.mp (frobeniusSq_eq_zero hdist)

end

end RecognitionPhysics.Exchange.Traces
