import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.NormalizedCaseReduction

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

def normalExtension {B : Type*} (M : Operator B) (x y : B → ℂ) (τ : ℂ) :
    Operator (B ⊕ Unit) :=
  Matrix.fromBlocks M (fun i _ => y i) (fun _ j => star (x j)) (fun _ _ => τ)

theorem normalExtension_normal {B : Type*} [Fintype B]
    (M : Operator B) (x y : B → ℂ) (τ : ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (hs : M *ᵥ x - τ • x = Mᴴ *ᵥ y - star τ • y) :
    (normalExtension M x y τ)ᴴ * normalExtension M x y τ =
      normalExtension M x y τ * (normalExtension M x y τ)ᴴ := by
  let A := normalExtension M x y τ
  have hu (i : B) : (Aᴴ * A) (Sum.inl i) (Sum.inr ()) =
      (A * Aᴴ) (Sum.inl i) (Sum.inr ()) := by
    have hi := congrFun hs i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply] at hi
    simp [A, normalExtension, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type]
    simp only [starRingEnd_apply]
    linear_combination -hi
  change Aᴴ * A = A * Aᴴ
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have hij := congrFun (congrFun hc i) j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        pure, Matrix.vecMulVec_apply, Pi.star_apply] at hij
      simp [A, normalExtension, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_sum_type]
      simp only [starRingEnd_apply]
      linear_combination hij
    | inr j => cases j; exact hu i
  | inr i =>
    cases i
    cases j with
    | inl j =>
      have hl := congrFun (congrFun (Matrix.isHermitian_conjTranspose_mul_self A).eq
        (Sum.inr ())) (Sum.inl j)
      have hr := congrFun (congrFun (Matrix.isHermitian_mul_conjTranspose_self A).eq
        (Sum.inr ())) (Sum.inl j)
      change star ((Aᴴ * A) (Sum.inl j) (Sum.inr ())) =
        (Aᴴ * A) (Sum.inr ()) (Sum.inl j) at hl
      change star ((A * Aᴴ) (Sum.inl j) (Sum.inr ())) =
        (A * Aᴴ) (Sum.inr ()) (Sum.inl j) at hr
      exact hl.symm.trans ((congrArg star (hu j)).trans hr)
    | inr j =>
      cases j
      simp only [dotProduct, Pi.star_apply] at hn
      simp [A, normalExtension, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_sum_type]
      simp only [starRingEnd_apply]
      linear_combination -hn

theorem normal_extension_eigen_residuals {B : Type*} [Fintype B] [DecidableEq B]
    (M : Operator B) (x y : B → ℂ) (τ : ℂ)
    (hc : Mᴴ * M - M * Mᴴ = pure y - pure x)
    (hn : star x ⬝ᵥ x = star y ⬝ᵥ y)
    (hs : M *ᵥ x - τ • x = Mᴴ *ᵥ y - star τ • y) (hy : y ≠ 0) :
    ∃ t : ℂ, ∃ z : B → ℂ, ∃ s : ℂ, z ≠ 0 ∧
      M *ᵥ z - t • z = -s • y ∧ Mᴴ *ᵥ z - star t • z = -s • x := by
  let A := normalExtension M x y τ
  obtain ⟨t, w, hw, hp, hm⟩ := normal_common_eigenvector A
    (normalExtension_normal M x y τ hc hn hs)
  let z : B → ℂ := fun i => w (Sum.inl i)
  let s := w (Sum.inr ())
  have hzp : M *ᵥ z + s • y = t • z := by
    ext i
    simpa [A, normalExtension, z, s, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, mul_comm] using congrFun hp (Sum.inl i)
  have hzm : Mᴴ *ᵥ z + s • x = star t • z := by
    ext i
    simpa [A, normalExtension, z, s, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Fintype.sum_sum_type, mul_comm] using
      congrFun hm (Sum.inl i)
  have hz : z ≠ 0 := by
    intro hz
    have hs0 : s • y = 0 := by simpa only [hz, Matrix.mulVec_zero, smul_zero,
      zero_add] using hzp
    have hs1 : s = 0 := (smul_eq_zero.mp hs0).resolve_right hy
    apply hw
    funext i
    cases i with
    | inl i => exact congrFun hz i
    | inr i => cases i; exact hs1
  refine ⟨t, z, s, hz, ?_, ?_⟩
  · ext i
    have hi := congrFun hzp i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hi
  · ext i
    have hi := congrFun hzm i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hi

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
