import RecognitionPhysics.Derivation.Foundation.SpatialAlternatingResponse

/-!
# Rotation symmetry of a bracket

The nonzero condition is essential. The conclusion concerns a
bracket with the transformation laws specified here.
-/

namespace RecognitionPhysics.Derivation.Foundation.SpatialRotationBracket

open Matrix
open scoped BigOperators
noncomputable section

abbrev Direction (D : ℕ) := Fin D → ℝ
abbrev Cubic (D : ℕ) :=
  Direction D →ₗ[ℝ] Direction D →ₗ[ℝ] Direction D →ₗ[ℝ] ℝ

def frame (D : ℕ) : Module.Basis (Fin D) ℝ (Direction D) := Pi.basisFun ℝ (Fin D)

def IsProperRotation {D : ℕ} (R : Matrix (Fin D) (Fin D) ℝ) : Prop :=
  R.transpose * R = 1 ∧ R.det = 1

def halfTurn {D : ℕ} (a b : Fin D) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.diagonal (SpatialAlternatingResponse.halfTurnSign a b)

private theorem halfTurnSign_factor {D : ℕ} (a b : Fin D) (hab : a ≠ b)
    (i : Fin D) :
    SpatialAlternatingResponse.halfTurnSign a b i =
      (if i = a then (-1 : ℝ) else 1) * (if i = b then (-1 : ℝ) else 1) := by
  by_cases hia : i = a
  · subst i
    simp [SpatialAlternatingResponse.halfTurnSign, hab]
  · by_cases hib : i = b
    · subst i
      simp [SpatialAlternatingResponse.halfTurnSign, hab, Ne.symm hab]
    · simp [SpatialAlternatingResponse.halfTurnSign, hia, hib]

theorem halfTurn_proper {D : ℕ} (a b : Fin D) (hab : a ≠ b) :
    IsProperRotation (halfTurn a b) := by
  constructor
  · simp only [halfTurn, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      unfold SpatialAlternatingResponse.halfTurnSign
      split_ifs <;> norm_num
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · rw [halfTurn, Matrix.det_diagonal]
    simp_rw [halfTurnSign_factor a b hab]
    rw [Finset.prod_mul_distrib]
    simp

theorem halfTurn_frame {D : ℕ} (a b i : Fin D) :
    halfTurn a b *ᵥ frame D i =
      SpatialAlternatingResponse.halfTurnSign a b i • frame D i := by
  simp only [frame, Pi.basisFun_apply, halfTurn, Matrix.diagonal_mulVec_single]
  funext j
  by_cases hji : j = i
  · subst j
    simp
  · simp [Pi.single_apply, hji]

def coefficients {D : ℕ} (t : Cubic D) (i j k : Fin D) : ℝ :=
  t (frame D i) (frame D j) (frame D k)

def RotationInvariant {D : ℕ} (t : Cubic D) : Prop :=
  ∀ R : Matrix (Fin D) (Fin D) ℝ, IsProperRotation R →
    ∀ u v w, t (R *ᵥ u) (R *ᵥ v) (R *ᵥ w) = t u v w

theorem halfTurnInvariant_of_rotationInvariant {D : ℕ} (t : Cubic D)
    (ht : RotationInvariant t) :
    SpatialAlternatingResponse.HalfTurnInvariant (coefficients t) := by
  intro a b hab i j k
  have h := ht (halfTurn a b) (halfTurn_proper a b hab)
    (frame D i) (frame D j) (frame D k)
  rw [halfTurn_frame, halfTurn_frame, halfTurn_frame] at h
  simpa only [coefficients, map_smul, LinearMap.smul_apply,
    smul_eq_mul, mul_assoc, mul_comm, mul_left_comm] using h.symm

theorem coefficients_nonzero {D : ℕ} (t : Cubic D)
    (hne : ∃ u v w, t u v w ≠ 0) :
    ∃ i j k, coefficients t i j k ≠ 0 := by
  by_contra hn
  push_neg at hn
  have ht : t = 0 := by
    apply (frame D).ext
    intro i
    apply (frame D).ext
    intro j
    apply (frame D).ext
    intro k
    exact hn i j k
  obtain ⟨u,v,w,h⟩ := hne
  rw [ht] at h
  exact h rfl

theorem rotation_invariant_response_forces_three {D : ℕ} (t : Cubic D)
    (hzero : ∀ v w, t v v w = 0)
    (hrot : RotationInvariant t) (hne : ∃ u v w, t u v w ≠ 0) : D = 3 := by
  apply SpatialAlternatingResponse.nonzero_response_forces_three (coefficients t)
  · intro i k
    exact hzero (frame D i) (frame D k)
  · exact halfTurnInvariant_of_rotationInvariant t hrot
  · exact coefficients_nonzero t hne

abbrev DirectionBracket (D : ℕ) := Direction D →ₗ[ℝ] Direction D →ₗ[ℝ] Direction D
abbrev DirectionPairing (D : ℕ) := Direction D →ₗ[ℝ] Direction D →ₗ[ℝ] ℝ

def bracketResponse {D : ℕ} (B : DirectionBracket D) (G : DirectionPairing D) :
    Cubic D where
  toFun u := G.comp (B u)
  map_add' u v := by
    ext w z
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply]
  map_smul' c u := by
    ext w z
    simp only [LinearMap.comp_apply, map_smul, LinearMap.smul_apply,
      RingHom.id_apply, smul_eq_mul]

@[simp] theorem bracketResponse_apply {D : ℕ} (B : DirectionBracket D)
    (G : DirectionPairing D) (u v w : Direction D) :
    bracketResponse B G u v w = G (B u v) w := rfl

theorem nonzero_equivariant_bracket_forces_three {D : ℕ}
    (B : DirectionBracket D) (G : DirectionPairing D)
    (hpositive : ∀ v, v ≠ 0 → 0 < G v v)
    (halt : ∀ v, B v v = 0)
    (hG : ∀ R : Matrix (Fin D) (Fin D) ℝ, IsProperRotation R →
      ∀ u v, G (R *ᵥ u) (R *ᵥ v) = G u v)
    (hB : ∀ R : Matrix (Fin D) (Fin D) ℝ, IsProperRotation R →
      ∀ u v, B (R *ᵥ u) (R *ᵥ v) = R *ᵥ (B u v))
    (hne : ∃ u v, B u v ≠ 0) : D = 3 := by
  apply rotation_invariant_response_forces_three (bracketResponse B G)
  · intro v w
    simp only [bracketResponse_apply, halt, map_zero, LinearMap.zero_apply]
  · intro R hR u v w
    simp only [bracketResponse_apply]
    rw [hB R hR]
    exact hG R hR (B u v) w
  · obtain ⟨u,v,hv⟩ := hne
    exact ⟨u,v,B u v, (ne_of_gt (hpositive (B u v) hv))⟩

end
end RecognitionPhysics.Derivation.Foundation.SpatialRotationBracket
