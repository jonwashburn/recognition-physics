import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.CoordinateSupport
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
attribute [local instance] Classical.propDecidable

theorem positive_spectral_support_subtype {B : Type*} [Fintype B] [DecidableEq B]
    {A : Operator B} (hA : A.PosSemidef) :
    ∃ U : Matrix B {i // hA.1.eigenvalues i ≠ 0} ℂ,
      Uᴴ * U = 1 ∧ A * (1 - U * Uᴴ) = 0 ∧
      Uᴴ * A * U = Matrix.diagonal (fun i => (hA.1.eigenvalues i.val : ℂ)) := by
  classical
  let p : B → Prop := fun i => hA.1.eigenvalues i ≠ 0
  let V : Operator B := hA.1.eigenvectorUnitary
  let E := coordinateInclusion p
  let d : B → ℂ := fun i => (hA.1.eigenvalues i : ℂ)
  let D := Matrix.diagonal d
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hspec : A = V * D * Vᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.1.spectral_theorem
  have hdiag : Vᴴ * A * V = D := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose] using
      hA.1.conjStarAlgAut_star_eigenvectorUnitary
  have hde : D * (E * Eᴴ) = D := by
    have h := diagonal_coordinateSupport_complement p d (by
      intro i hi
      have hz : hA.1.eigenvalues i = 0 := not_ne_iff.mp hi
      simp only [d, hz, Complex.ofReal_zero])
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
    exact h.symm
  let U := V * E
  have hgram : Uᴴ * U = 1 := by
    calc
      _ = Eᴴ * (Vᴴ * V) * E := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Eᴴ * E := by rw [hV, Matrix.mul_one]
      _ = 1 := coordinateInclusion_isometry p
  have hsupp : A * (U * Uᴴ) = A := by
    calc
      _ = (V * D * Vᴴ) * (U * Uᴴ) :=
        congrArg (fun T : Operator B => T * (U * Uᴴ)) hspec
      _ = V * D * (Vᴴ * V) * (E * Eᴴ) * Vᴴ := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V * (D * (E * Eᴴ)) * Vᴴ := by
        rw [hV, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = A := by rw [hde]; exact hspec.symm
  refine ⟨U, hgram, ?_, ?_⟩
  · rw [Matrix.mul_sub, Matrix.mul_one, hsupp, sub_self]
  · calc
      _ = Eᴴ * (Vᴴ * A * V) * E := by
        simp only [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Eᴴ * D * E := by rw [hdiag]
      _ = _ := by
        rw [coordinateInclusion_sandwich,
          Matrix.submatrix_diagonal d Subtype.val Subtype.val_injective]
        rfl

theorem positive_spectral_support {B : Type*} [Fintype B] [DecidableEq B]
    {A : Operator B} (hA : A.PosSemidef) :
    ∃ r : ℕ, r ≤ Fintype.card B ∧ (A ≠ 0 → 0 < r) ∧
      ∃ U : Matrix B (Fin r) ℂ, Uᴴ * U = 1 ∧
        A * (1 - U * Uᴴ) = 0 ∧ (Uᴴ * A * U).PosDef := by
  classical
  let I := {i // hA.1.eigenvalues i ≠ 0}
  obtain ⟨U₀, hgram, hsupp, hdiag⟩ := positive_spectral_support_subtype hA
  let r := Fintype.card I
  let e : Fin r ≃ I := (Fintype.equivFin I).symm
  let U : Matrix B (Fin r) ℂ := U₀.submatrix id e
  have hr : A ≠ 0 → 0 < r := by
    intro hne
    have hI : Nonempty I := by
      by_contra hn
      apply hne
      apply hA.1.eigenvalues_eq_zero_iff.mp
      ext i
      by_contra hi
      exact hn ⟨⟨i, hi⟩⟩
    exact Fintype.card_pos_iff.mpr hI
  have hgg : Uᴴ * U = (U₀ᴴ * U₀).submatrix e e := by
    simp only [U, Matrix.conjTranspose_submatrix]
    exact (Matrix.submatrix_mul U₀ᴴ U₀ e id e Function.bijective_id).symm
  have hproj : U * Uᴴ = U₀ * U₀ᴴ := by
    simp only [U, Matrix.conjTranspose_submatrix]
    simpa only [Matrix.submatrix_id_id] using
      Matrix.submatrix_mul_equiv U₀ U₀ᴴ id e id
  have hleft : Uᴴ * A = (U₀ᴴ * A).submatrix e id := by
    simp only [U, Matrix.conjTranspose_submatrix]
    simpa only [Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul U₀ᴴ A e id id Function.bijective_id).symm
  have hcomp : Uᴴ * A * U = (U₀ᴴ * A * U₀).submatrix e e := by
    rw [hleft]
    exact (Matrix.submatrix_mul (U₀ᴴ * A) U₀ e id e Function.bijective_id).symm
  refine ⟨r, Fintype.card_subtype_le _, hr, U, ?_, ?_, ?_⟩
  · rw [hgg, hgram]
    exact Matrix.submatrix_one e e.injective
  · rw [hproj]
    exact hsupp
  · rw [hcomp, hdiag, Matrix.submatrix_diagonal _ e e.injective]
    apply Matrix.PosDef.diagonal
    intro i
    apply Complex.zero_lt_real.mpr
    exact lt_of_le_of_ne (hA.eigenvalues_nonneg (e i).val) (Ne.symm (e i).property)

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
