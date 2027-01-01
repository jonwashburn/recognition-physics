import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.RankReduction

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem partialTransposeLeft_pure_product {A B : Type*}
    (u : A → ℂ) (v : B → ℂ) :
    partialTransposeLeft (pure (productVector u v)) =
      pure (productVector (star u) v) := by
  ext i j
  simp only [partialTransposeLeft, pure, productVector, Matrix.vecMulVec_apply,
    Pi.star_apply, StarMul.star_mul, star_star]
  ring

theorem productVector_star_left_ne_zero {A B : Type*}
    {u : A → ℂ} {v : B → ℂ} (h : productVector u v ≠ 0) :
    productVector (star u) v ≠ 0 := by
  intro hz
  apply h
  ext ⟨i,j⟩
  by_cases hu : u i = 0
  · simp [productVector, hu]
  · have hi : star (u i) * v j = 0 := congrFun hz (i,j)
    have hv := (mul_eq_zero.mp hi).resolve_left (star_ne_zero.mpr hu)
    simp [productVector, hv]

def pptRank {B : Type*} [Fintype B] [DecidableEq B]
    (X : Bipartite (Fin 2) B) : ℕ :=
  operatorRank X + operatorRank (partialTransposeLeft X)

theorem PPT.peel_common_product {B : Type*} [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (hp : CommonProductRange X) :
    ∃ (u : Fin 2 → ℂ) (v : B → ℂ) (t : ℝ), 0 < t ∧
      PPT (X - t • pure (productVector u v)) ∧
      pptRank (X - t • pure (productVector u v)) < pptRank X := by
  obtain ⟨u,v,hv,⟨w,hw⟩,⟨z,hz⟩⟩ := hp
  have hw0 : X *ᵥ w ≠ 0 := by rwa [hw]
  have hz0 : partialTransposeLeft X *ᵥ z ≠ 0 := by
    rw [hz]
    exact productVector_star_left_ne_zero hv
  let q := (star w ⬝ᵥ X *ᵥ w).re
  let r := (star z ⬝ᵥ partialTransposeLeft X *ᵥ z).re
  have hq : 0 < q := positive_range_quadratic_pos hX.1 w hw0
  have hr : 0 < r := positive_range_quadratic_pos hX.left_positive z hz0
  let t := min q⁻¹ r⁻¹
  have ht : 0 < t := lt_min (inv_pos.mpr hq) (inv_pos.mpr hr)
  have htq : t * q ≤ 1 := by
    calc
      _ ≤ q⁻¹ * q := mul_le_mul_of_nonneg_right (min_le_left _ _) hq.le
      _ = _ := inv_mul_cancel₀ (ne_of_gt hq)
  have htr : t * r ≤ 1 := by
    calc
      _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
      _ = _ := inv_mul_cancel₀ (ne_of_gt hr)
  let Y := X - t • pure (productVector u v)
  have hpt : partialTransposeLeft Y =
      partialTransposeLeft X - t • pure (productVector (star u) v) := by
    rw [← partialTransposeLeft_pure_product]
    rfl
  have hy : Y.PosSemidef := by
    simpa only [hw] using positive_range_sub_pure hX.1 w t ht.le htq
  have hyp : (partialTransposeLeft Y).PosSemidef := by
    rw [hpt]
    simpa only [hz] using positive_range_sub_pure hX.left_positive z t ht.le htr
  have hY : PPT Y := ⟨hy, by
    simpa only [partialTransposeLeft_eq, Matrix.transpose_transpose] using hyp.transpose⟩
  have hk : ∀ x, X *ᵥ x = 0 → Y *ᵥ x = 0 := by
    intro x hx
    simpa only [hw] using range_sub_pure_kernel hX.1.1 w x hx t
  have hkp : ∀ x, partialTransposeLeft X *ᵥ x = 0 →
      partialTransposeLeft Y *ᵥ x = 0 := by
    intro x hx
    rw [hpt]
    simpa only [hz] using range_sub_pure_kernel hX.left_positive.1 z x hx t
  have hl := operatorRank_le_of_kernel hk
  have hlp := operatorRank_le_of_kernel hkp
  refine ⟨u,v,t,ht,hY,?_⟩
  change operatorRank Y + operatorRank (partialTransposeLeft Y) <
    operatorRank X + operatorRank (partialTransposeLeft X)
  rcases le_total q⁻¹ r⁻¹ with he | he
  · have hend : t * q = 1 := by
      dsimp [t]
      rw [min_eq_left he, inv_mul_cancel₀ (ne_of_gt hq)]
    have hyw : Y *ᵥ w = 0 := by
      simpa only [hw] using range_sub_pure_endpoint_kernel hX.1 w t hend
    have hs := operatorRank_lt_of_kernel hk w hyw hw0
    omega
  · have hend : t * r = 1 := by
      dsimp [t]
      rw [min_eq_right he, inv_mul_cancel₀ (ne_of_gt hr)]
    have hyz : partialTransposeLeft Y *ᵥ z = 0 := by
      rw [hpt]
      simpa only [hz] using range_sub_pure_endpoint_kernel hX.left_positive z t hend
    have hs := operatorRank_lt_of_kernel hkp z hyz hz0
    omega

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
