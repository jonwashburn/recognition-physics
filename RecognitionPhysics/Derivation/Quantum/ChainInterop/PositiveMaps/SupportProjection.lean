import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SupportCompression

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem localRightMatrix_conjTranspose {A B C : Type*} [DecidableEq A]
    (S : Matrix C B ℂ) :
    (localRightMatrix (A := A) S)ᴴ = localRightMatrix Sᴴ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b
  · subst b
    simp [localRightMatrix, Matrix.conjTranspose_apply]
  · simp [localRightMatrix, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem localRightMatrix_sub {A B C : Type*} [DecidableEq A]
    (S T : Matrix C B ℂ) :
    localRightMatrix (A := A) (S - T) = localRightMatrix S - localRightMatrix T := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a = b <;> simp [localRightMatrix, h]

theorem PPT.mul_localRightMatrix_zero_of_corner {B : Type*}
    [Fintype B] [DecidableEq B] {X : Bipartite (Fin 2) B} (hX : PPT X)
    (hc : ∀ x, localBlock X 0 0 *ᵥ x = 0 → localBlock X 1 1 *ᵥ x = 0)
    (K : Operator B) (hK : localBlock X 0 0 * K = 0) :
    X * localRightMatrix K = 0 := by
  ext ⟨b,i⟩ ⟨a,j⟩
  have hk : localBlock X 0 0 *ᵥ (fun k => K k j) = 0 := by
    ext k
    exact congrArg (fun M : Operator B => M k j) hK
  change (X *ᵥ localLift a (fun k => K k j)) (b,i) = 0
  exact congrFun (hX.common_corner_kernel hc a _ hk) (b,i)

theorem PPT.support_reconstruction {B C : Type*} [Fintype B] [DecidableEq B]
    [Fintype C] {X : Bipartite (Fin 2) B} (hX : PPT X)
    (hc : ∀ x, localBlock X 0 0 *ᵥ x = 0 → localBlock X 1 1 *ᵥ x = 0)
    (U : Matrix B C ℂ) (hA : localBlock X 0 0 * (1 - U * Uᴴ) = 0) :
    X = localCongruence U (localCongruence Uᴴ X) := by
  have hz := hX.mul_localRightMatrix_zero_of_corner hc (1 - U * Uᴴ) hA
  rw [localRightMatrix_sub, localRightMatrix_one, Matrix.mul_sub, Matrix.mul_one,
    sub_eq_zero] at hz
  have hh : (localRightMatrix (A := Fin 2) (U * Uᴴ))ᴴ =
      localRightMatrix (A := Fin 2) (U * Uᴴ) := by
    rw [localRightMatrix_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  have hl : localRightMatrix (U * Uᴴ) * X = X := by
    have h := congrArg Matrix.conjTranspose hz
    simpa only [Matrix.conjTranspose_mul, hh, hX.1.1.eq] using h.symm
  rw [localCongruence_comp]
  unfold localCongruence
  rw [hh, hl]
  exact hz

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
