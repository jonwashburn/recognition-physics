import RecognitionPhysics.Derivation.Foundation.WilsonIntegerMinorBounds
import RecognitionPhysics.Derivation.Foundation.WilsonWeightedProjectionBounds

namespace RecognitionPhysics.Derivation.Foundation.WilsonIntegerConstraintInterpolation
open Matrix Finset Function WilsonWeightedVolumeProjection WilsonWeightedProjectionBounds
open scoped BigOperators
noncomputable section
variable {m n : ℕ}

def augmented (A : Matrix (Fin m) (Fin (m+n)) ℤ) (p : Fin n → Fin (m+n)) :
    Matrix (Fin (m+n)) (Fin (m+n)) ℤ :=
  fun i j => Sum.elim (fun k => A k j) (fun k => if p k = j then 1 else 0)
    (finSumFinEquiv.symm i)

theorem augmented_constraint (A : Matrix (Fin m) (Fin (m+n)) ℤ)
    (p : Fin n → Fin (m+n)) (y : Fin (m+n) → ℝ) (i : Fin m) :
    ((augmented A p).map (Int.castRingHom ℝ) *ᵥ y) (finSumFinEquiv (.inl i)) =
      (A.map (Int.castRingHom ℝ) *ᵥ y) i := by
  simp [augmented, Matrix.mulVec, dotProduct]

theorem augmented_coordinate (A : Matrix (Fin m) (Fin (m+n)) ℤ)
    (p : Fin n → Fin (m+n)) (y : Fin (m+n) → ℝ) (i : Fin n) :
    ((augmented A p).map (Int.castRingHom ℝ) *ᵥ y) (finSumFinEquiv (.inr i)) =
      y (p i) := by
  simp [augmented, Matrix.mulVec, dotProduct]

theorem selected_minor_injective (J : Matrix (Fin (m+n)) (Fin n) ℝ)
    (p : Fin n → Fin (m+n)) (hd : (J.submatrix p id).det ≠ 0) :
    Function.Injective p := by
  have hli := Matrix.linearIndependent_rows_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  intro i j hij
  apply hli.injective
  funext k
  change J (p i) k = J (p j) k
  rw [hij]

theorem augmented_det_ne_zero (A : Matrix (Fin m) (Fin (m+n)) ℤ)
    (J : Matrix (Fin (m+n)) (Fin n) ℝ)
    (hker : ∀ y, A.map (Int.castRingHom ℝ) *ᵥ y = 0 ↔ ∃ c, J *ᵥ c = y)
    (p : Fin n → Fin (m+n)) (hd : (J.submatrix p id).det ≠ 0) :
    (augmented A p).det ≠ 0 := by
  let M := (augmented A p).map (Int.castRingHom ℝ)
  have hz (y : Fin (m+n) → ℝ) (hy : M *ᵥ y = 0) : y = 0 := by
    have hAy : A.map (Int.castRingHom ℝ) *ᵥ y = 0 := by
      funext i
      simpa only [M, augmented_constraint, Pi.zero_apply] using
        congrFun hy (finSumFinEquiv (.inl i))
    obtain ⟨c, hc⟩ := (hker y).mp hAy
    have hpin : (J.submatrix p id) *ᵥ c = 0 := by
      funext i
      have h := congrFun hy (finSumFinEquiv (.inr i))
      simp only [M, augmented_coordinate, Pi.zero_apply] at h
      change (J *ᵥ c) (p i) = 0
      rw [hc, h]
    have hinj := Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
    have hc0 : c = 0 := hinj (by simpa using hpin)
    simpa [hc0] using hc.symm
  have hinj : Function.Injective M.mulVec := by
    intro v w hvw
    have h : M *ᵥ (v-w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    exact sub_eq_zero.mp (hz _ h)
  have hdM : M.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj))
  have hcast : M.det = ((augmented A p).det : ℝ) :=
    ((Int.castRingHom ℝ).map_det (augmented A p)).symm
  intro h
  apply hdM
  rw [hcast, h, Int.cast_zero]

theorem augmented_column_squares (A : Matrix (Fin m) (Fin (m+n)) ℤ)
    (p : Fin n → Fin (m+n)) (hp : Function.Injective p) (j : Fin (m+n)) :
    (∑ i, (((augmented A p) i j : ℤ) : ℝ)^2) ≤
      (∑ i, ((A i j : ℤ) : ℝ)^2) + 1 := by
  have hpin : (∑ i : Fin n, (if p i = j then (1 : ℝ) else 0)^2) ≤ 1 := by
    by_cases h : ∃ k, p k = j
    · obtain ⟨k, hk⟩ := h
      simp [← hk, hp.eq_iff]
    · have hne : ∀ k, p k ≠ j := by simpa using h
      simp [hne]
  rw [← finSumFinEquiv.sum_comp (fun i : Fin (m+n) =>
    (((augmented A p) i j : ℤ) : ℝ)^2)]
  simpa [Fintype.sum_sum_type, augmented] using add_le_add_left hpin
    (∑ i : Fin m, ((A i j : ℤ) : ℝ)^2)

theorem augmented_inverse_entry_bound (A : Matrix (Fin m) (Fin (m+n)) ℤ)
    (p : Fin n → Fin (m+n)) (hp : Function.Injective p)
    (hd : (augmented A p).det ≠ 0) (ν : ℝ) (hν : 1 ≤ ν)
    (hcol : ∀ j, (∑ i, ((A i j : ℤ) : ℝ)^2) + 1 ≤ ν^2)
    (i j : Fin (m+n)) :
    |(((augmented A p).map (Int.castRingHom ℝ))⁻¹) i j| ≤ ν^(m+n) := by
  have hcols (k : Fin (m+n)) :
      (∑ l, (((augmented A p).map (Int.castRingHom ℝ)) l k)^2) ≤ ν^2 :=
    (augmented_column_squares A p hp k).trans (hcol k)
  have h := WilsonIntegerMinorBounds.integer_inverse_coordinate_bound
    (augmented A p) (Pi.single j 1) hd ν (by linarith) (by
      intro k c
      by_cases hkc : k = c
      · subst k
        simp only [Matrix.updateCol_self]
        have hs : (∑ l : Fin (m+n), ((Pi.single j 1 : Fin (m+n) → ℝ) l)^2) = 1 := by
          simp [Pi.single_apply]
        rw [hs]
        nlinarith
      · simpa [Matrix.updateCol_ne hkc] using hcols k) i
  simpa using h

theorem interpolation_entry_bound (A : Matrix (Fin m) (Fin (m+n)) ℤ)
    (J : Matrix (Fin (m+n)) (Fin n) ℝ)
    (hker : ∀ y, A.map (Int.castRingHom ℝ) *ᵥ y = 0 ↔ ∃ c, J *ᵥ c = y)
    (p : Fin n → Fin (m+n)) (hd : (J.submatrix p id).det ≠ 0)
    (ν : ℝ) (hν : 1 ≤ ν)
    (hcol : ∀ j, (∑ i, ((A i j : ℤ) : ℝ)^2) + 1 ≤ ν^2)
    (a : Fin (m+n)) (j : Fin n) :
    |(J * (J.submatrix p id)⁻¹) a j| ≤ ν^(m+n) := by
  let M := (augmented A p).map (Int.castRingHom ℝ)
  let c := (J.submatrix p id)⁻¹ *ᵥ Pi.single j (1 : ℝ)
  let y := J *ᵥ c
  have hyA : A.map (Int.castRingHom ℝ) *ᵥ y = 0 :=
    (hker y).mpr ⟨c, rfl⟩
  have hpin : (J.submatrix p id) *ᵥ c = Pi.single j 1 := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  have hMy : M *ᵥ y = Pi.single (finSumFinEquiv (.inr j)) 1 := by
    funext i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl k =>
      change ((augmented A p).map (Int.castRingHom ℝ) *ᵥ y)
        (finSumFinEquiv (.inl k)) = _
      rw [augmented_constraint, hyA]
      simp only [Pi.zero_apply, Pi.single_apply, Equiv.apply_eq_iff_eq,
        reduceCtorEq, ↓reduceIte]
    | inr k =>
      have h := congrFun hpin k
      change y (p k) = (Pi.single j 1 : Fin n → ℝ) k at h
      change ((augmented A p).map (Int.castRingHom ℝ) *ᵥ y)
        (finSumFinEquiv (.inr k)) = _
      rw [augmented_coordinate, h]
      simp only [Pi.single_apply, Equiv.apply_eq_iff_eq, Sum.inr.injEq]
  have hdA := augmented_det_ne_zero A J hker p hd
  have hdM : M.det ≠ 0 := by
    rw [show M.det = ((augmented A p).det : ℝ) from
      ((Int.castRingHom ℝ).map_det (augmented A p)).symm]
    exact_mod_cast hdA
  have hy : y = M⁻¹ *ᵥ Pi.single (finSumFinEquiv (.inr j)) 1 := by
    rw [← hMy, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdM), Matrix.one_mulVec]
  have hya : (J * (J.submatrix p id)⁻¹) a j = M⁻¹ a (finSumFinEquiv (.inr j)) := by
    simpa [y, c, Matrix.mulVec_mulVec] using congrFun hy a
  rw [hya]
  exact augmented_inverse_entry_bound A p (selected_minor_injective J p hd) hdA ν hν hcol _ _

end
end RecognitionPhysics.Derivation.Foundation.WilsonIntegerConstraintInterpolation
