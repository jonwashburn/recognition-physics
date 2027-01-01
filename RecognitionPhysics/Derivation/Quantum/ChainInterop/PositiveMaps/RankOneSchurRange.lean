import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.RankOneNormalExtension
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Tiles

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem pure_kernel_orthogonal {B : Type*} [Fintype B]
    (v w : B → ℂ) (h : pure v *ᵥ w = 0) : star w ⬝ᵥ v = 0 := by
  have hh : star v ⬝ᵥ w = 0 := sum_pure_kernel (fun _ : Unit => v) w
    (by simpa only [Fintype.sum_unique] using h) ()
  rw [Matrix.star_dotProduct w v, hh, star_zero]

theorem PPT.rank_one_schur_shift_common_product {B : Type*}
    [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (x y : B → ℂ) (τ : ℂ)
    (hp : localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1 = pure x)
    (hm : localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ = pure y)
    (hy : y ≠ 0)
    (hs : localBlock X 0 1 *ᵥ x - τ • x =
      (localBlock X 0 1)ᴴ *ᵥ y - star τ • y) : CommonProductRange X := by
  let M := localBlock X 0 1
  have hc : Mᴴ * M - M * Mᴴ = pure y - pure x := by
    rw [← hm, ← hp]
    exact (schur_complements_difference B M (localBlock X 1 1)).symm
  have hn : star x ⬝ᵥ x = star y ⬝ᵥ y := by
    have ht := schur_complements_trace B M (localBlock X 1 1)
    rw [hp, hm] at ht
    simpa only [Matrix.trace, pure, Matrix.vecMulVec_apply, dotProduct,
      Pi.star_apply, mul_comm] using ht
  obtain ⟨t, z, s, hz, hrp, hrm⟩ :=
    normal_extension_eigen_residuals M x y τ hc hn hs hy
  have hplus : star t • z - Mᴴ *ᵥ z = s • x := by
    ext i
    have hi := congrFun hrm i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  have hminus : t • z - M *ᵥ z = s • y := by
    ext i
    have hi := congrFun hrp i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  obtain ⟨hr, ht⟩ := (hX.normalized_common_range_iff_kernel_orthogonal h0
    (star t) z).mpr (by
      constructor
      · intro w hw
        rw [hp] at hw
        change star w ⬝ᵥ (star t • z - Mᴴ *ᵥ z) = 0
        rw [hplus, dotProduct_smul, pure_kernel_orthogonal x w hw, smul_zero]
      · intro w hw
        rw [hm] at hw
        change star w ⬝ᵥ (star (star t) • z - M *ᵥ z) = 0
        rw [star_star, hminus, dotProduct_smul, pure_kernel_orthogonal y w hw,
          smul_zero])
  refine ⟨fun a => if a = 0 then 1 else star t, z, ?_, hr, ht⟩
  intro hzero
  apply hz
  funext j
  have h := congr_fun hzero (0, j)
  simpa [productVector] using h

def RankTwoSchurShiftTarget : Prop :=
  ∀ X : Bipartite (Fin 2) (Fin 3), PPT X → localBlock X 0 0 = 1 →
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1))) = 2 →
    Module.finrank ℂ (LinearMap.ker (Matrix.toEuclideanLin
      (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ))) = 2 →
    (localBlock X 0 1)ᴴ * localBlock X 0 1 ≠
      localBlock X 0 1 * (localBlock X 0 1)ᴴ →
    ∃ x y : Fin 3 → ℂ, ∃ τ : ℂ,
      localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1 = pure x ∧
      localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ = pure y ∧
      y ≠ 0 ∧ localBlock X 0 1 *ᵥ x - τ • x =
        (localBlock X 0 1)ᴴ *ᵥ y - star τ • y

theorem normalized_product_range_of_rank_two_schur_shift
    (h : RankTwoSchurShiftTarget) : NormalizedProductRangeTarget := by
  apply normalized_product_range_iff_rank_two_kernel.mpr
  intro X hX h0 hplus hminus hn
  obtain ⟨x, y, τ, hp, hm, hy, hs⟩ := h X hX h0 hplus hminus hn
  exact hX.rank_one_schur_shift_common_product h0 x y τ hp hm hy hs

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
