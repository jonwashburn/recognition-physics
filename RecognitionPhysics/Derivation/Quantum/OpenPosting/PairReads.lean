import Mathlib
import RecognitionPhysics.Derivation.Quantum.OpenPosting.TwoEnds

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

open Matrix
open scoped Kronecker

variable {RA RB : Type*} [Fintype RA] [Fintype RB] [DecidableEq RA] [DecidableEq RB]

noncomputable def readFirst (M : Matrix RA RA ℂ) :
    EuclideanSpace ℂ (RA × RB) →ₗ[ℂ] EuclideanSpace ℂ (RA × RB) :=
  (M ⊗ₖ (1 : Matrix RB RB ℂ)).toEuclideanLin

noncomputable def readSecond (N : Matrix RB RB ℂ) :
    EuclideanSpace ℂ (RA × RB) →ₗ[ℂ] EuclideanSpace ℂ (RA × RB) :=
  ((1 : Matrix RA RA ℂ) ⊗ₖ N).toEuclideanLin

theorem toEuclideanLin_twice {S : Type*} [Fintype S] [DecidableEq S] (H Q : Matrix S S ℂ)
    (v : EuclideanSpace ℂ S) : H.toEuclideanLin (Q.toEuclideanLin v) = (H * Q).toEuclideanLin v := by
  apply PiLp.ext
  intro i
  change (H *ᵥ (Q *ᵥ ⇑v)) i = ((H * Q) *ᵥ ⇑v) i
  rw [Matrix.mulVec_mulVec]

theorem reads_of_two_bodies_commute (M : Matrix RA RA ℂ) (N : Matrix RB RB ℂ) (v : EuclideanSpace ℂ (RA × RB)) :
    readFirst M (readSecond N v) = readSecond N (readFirst M v) := by
  unfold readFirst readSecond
  rw [toEuclideanLin_twice, toEuclideanLin_twice, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  simp only [one_mul, mul_one]

theorem toEuclideanLin_one_apply {S : Type*} [Fintype S] [DecidableEq S] (v : EuclideanSpace ℂ S) :
    (1 : Matrix S S ℂ).toEuclideanLin v = v := by
  apply PiLp.ext
  intro i
  change ((1 : Matrix S S ℂ) *ᵥ ⇑v) i = v i
  rw [Matrix.one_mulVec]

theorem readFirst_endRead (M : Matrix RA RA ℂ) (hM : M.IsHermitian) (hMM : M * M = 1) :
    EndRead (readFirst (RB := RB) M) where
  kept := by
    have hH : (M ⊗ₖ (1 : Matrix RB RB ℂ)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_kronecker, hM.eq, Matrix.conjTranspose_one]
    exact Matrix.isHermitian_iff_isSymmetric.mp hH
  twice := by
    intro x
    unfold readFirst
    rw [toEuclideanLin_twice, ← Matrix.mul_kronecker_mul, hMM, mul_one, Matrix.one_kronecker_one]
    exact toEuclideanLin_one_apply x

theorem readSecond_endRead (N : Matrix RB RB ℂ) (hN : N.IsHermitian) (hNN : N * N = 1) :
    EndRead (readSecond (RA := RA) N) where
  kept := by
    have hH : ((1 : Matrix RA RA ℂ) ⊗ₖ N).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_kronecker, hN.eq, Matrix.conjTranspose_one]
    exact Matrix.isHermitian_iff_isSymmetric.mp hH
  twice := by
    intro x
    unfold readSecond
    rw [toEuclideanLin_twice, ← Matrix.mul_kronecker_mul, hNN, mul_one, Matrix.one_kronecker_one]
    exact toEuclideanLin_one_apply x

theorem two_bodies_two_ends (ψ : EuclideanSpace ℂ (RA × RB)) (hψ : ‖ψ‖ = 1) (M₀ M₁ : Matrix RA RA ℂ)
    (N₀ N₁ : Matrix RB RB ℂ) (hM₀ : M₀.IsHermitian) (hM₁ : M₁.IsHermitian) (hN₀ : N₀.IsHermitian)
    (hN₁ : N₁.IsHermitian) (h₀ : M₀ * M₀ = 1) (h₁ : M₁ * M₁ = 1) (k₀ : N₀ * N₀ = 1) (k₁ : N₁ * N₁ = 1) :
    TwoEnds ψ (readFirst M₀) (readFirst M₁) (readSecond N₀) (readSecond N₁) ∧
      |chsh ψ (readFirst M₀) (readFirst M₁) (readSecond N₀) (readSecond N₁)| ≤ 2 * Real.sqrt 2 := by
  have h : TwoEnds ψ (readFirst M₀) (readFirst M₁) (readSecond N₀) (readSecond N₁) :=
    ⟨hψ, readFirst_endRead M₀ hM₀ h₀, readFirst_endRead M₁ hM₁ h₁, readSecond_endRead N₀ hN₀ k₀,
      readSecond_endRead N₁ hN₁ k₁, fun x => reads_of_two_bodies_commute M₀ N₀ x,
      fun x => reads_of_two_bodies_commute M₀ N₁ x, fun x => reads_of_two_bodies_commute M₁ N₀ x,
      fun x => reads_of_two_bodies_commute M₁ N₁ x⟩
  exact ⟨h, (given_two_ends_the_ceiling h).1⟩

theorem first_and_second_turns_agree :
    readFirst (RB := RB) (Complex.I • (1 : Matrix RA RA ℂ)) =
      readSecond (RA := RA) (Complex.I • (1 : Matrix RB RB ℂ)) := by
  unfold readFirst readSecond
  congr 1
  ext p q
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

end RecognitionPhysics.Derivation.Quantum.OpenPosting
