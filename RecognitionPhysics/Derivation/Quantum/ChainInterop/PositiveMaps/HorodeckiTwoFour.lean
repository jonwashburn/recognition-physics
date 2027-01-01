import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.HorodeckiMatrix
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Tiles
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem horodecki_range_obstruction (a₀ a₁ b₀ b₁ b₂ b₃ : ℂ)
    (h₀ : a₀ * b₀ = a₁ * b₁) (h₁ : a₀ * b₁ = a₁ * b₂)
    (h₂ : -2*a₀*b₂ - a₁*b₀ + 2*a₁*b₃ = 0)
    (g₀ : star a₀ * b₂ = star a₁ * b₁)
    (g₁ : star a₀ * b₃ = star a₁ * b₂)
    (g₂ : -2*star a₀*b₁ + 2*star a₁*b₀ - star a₁*b₃ = 0) :
    (a₀ = 0 ∧ a₁ = 0) ∨ (b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0 ∧ b₃ = 0) := by
  by_cases ha₀ : a₀ = 0
  · by_cases ha₁ : a₁ = 0
    · exact Or.inl ⟨ha₀, ha₁⟩
    · right
      have hb₁ : b₁ = 0 := (mul_eq_zero.mp (by simpa [ha₀] using h₀.symm)).resolve_left ha₁
      have hb₂ : b₂ = 0 := (mul_eq_zero.mp (by simpa [ha₀] using h₁.symm)).resolve_left ha₁
      have he : -b₀ + 2*b₃ = 0 := by
        have hx : a₁ * (-b₀ + 2*b₃) = 0 := by
          simp only [ha₀, mul_zero, zero_mul, zero_sub] at h₂
          linear_combination h₂
        exact (mul_eq_zero.mp hx).resolve_left ha₁
      have hg : 2*b₀ - b₃ = 0 := by
        have hx : star a₁ * (2*b₀ - b₃) = 0 := by
          simp only [ha₀, star_zero, mul_zero, zero_mul, zero_add] at g₂
          linear_combination g₂
        exact (mul_eq_zero.mp hx).resolve_left (star_ne_zero.mpr ha₁)
      refine ⟨?_, hb₁, hb₂, ?_⟩
      · linear_combination (1/3 : ℂ)*he + (2/3 : ℂ)*hg
      · linear_combination (2/3 : ℂ)*he + (1/3 : ℂ)*hg
  · right
    have hb₁ : b₁ = 0 := by
      by_cases ha₁ : a₁ = 0
      · exact (mul_eq_zero.mp (by simpa [ha₁] using h₁)).resolve_left ha₀
      · by_contra hb₁
        have hn : (a₀*star a₀ - a₁*star a₁)*b₁ = 0 := by
          linear_combination star a₀*h₁ + a₁*g₀
        have he : a₀*star a₀ = a₁*star a₁ :=
          sub_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right hb₁)
        have hk : a₁*star a₀*b₀ = 0 := by
          linear_combination -(star a₀)*h₂ + 2*a₁*g₁ - 2*b₂*he
        have hb₀ := (mul_eq_zero.mp hk).resolve_left
          (mul_ne_zero ha₁ (star_ne_zero.mpr ha₀))
        apply hb₁
        exact (mul_eq_zero.mp (by simpa [hb₀] using h₀.symm)).resolve_left ha₁
    have hb₀ : b₀ = 0 :=
      (mul_eq_zero.mp (by simpa [hb₁] using h₀)).resolve_left ha₀
    have hb₂ : b₂ = 0 :=
      (mul_eq_zero.mp (by simpa [hb₁] using g₀)).resolve_left (star_ne_zero.mpr ha₀)
    have hb₃ : b₃ = 0 :=
      (mul_eq_zero.mp (by simpa [hb₂] using g₁)).resolve_left (star_ne_zero.mpr ha₀)
    exact ⟨hb₀, hb₁, hb₂, hb₃⟩

theorem horodecki_product_kernel_zero (a : Fin 2 → ℂ) (b : Fin 4 → ℂ)
    (h : ∀ k, star (horodeckiKernel k) ⬝ᵥ productVector a b = 0)
    (g : ∀ k, star (horodeckiReflectedKernel k) ⬝ᵥ productVector a (star b) = 0) :
    productVector a b = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have g₀ := congrArg star (g 1)
  have g₁ := congrArg star (g 0)
  have g₂ := congrArg star (g 2)
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_succ] at h₀ h₁ h₂ g₀ g₁ g₂
  norm_num [
    horodeckiKernel, horodeckiReflectedKernel, horodeckiIndex, productVector,
    Fin.ext_iff, Fin.rev, star_add, StarMul.star_mul, star_neg, star_sub] at h₀ h₁ h₂ g₀ g₁ g₂
  have hf : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := by decide
  simp only [hf] at h₂ g₁ g₂
  simp only [starRingEnd_apply] at g₀ g₁ g₂
  have hz := horodecki_range_obstruction (a 0) (a 1) (b 0) (b 1) (b 2) (b 3)
    (by linear_combination h₀) (by linear_combination h₁)
    (by linear_combination h₂) (by linear_combination g₀)
    (by linear_combination g₁) (by linear_combination g₂)
  rcases hz with ⟨ha₀,ha₁⟩ | ⟨hb₀,hb₁,hb₂,hb₃⟩
  · ext ⟨i,j⟩
    fin_cases i <;> simp [productVector, ha₀, ha₁]
  · ext ⟨i,j⟩
    fin_cases j <;> simp [productVector, hb₀, hb₁, hb₂, hb₃]

theorem horodeckiTwoFour_not_separable : ¬Separable horodeckiTwoFour := by
  rintro ⟨n, a, b, hρ⟩
  have ht : partialTranspose horodeckiTwoFour =
      ∑ l, pure (productVector (a l) (star (b l))) := by
    rw [hρ]
    ext i j
    simp only [partialTranspose, pure, productVector, Matrix.sum_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, StarMul.star_mul, star_star]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hv (l : Fin n) : productVector (a l) (b l) = 0 := by
    apply horodecki_product_kernel_zero
    · intro k
      have hk := horodeckiTwoFour_kernel k
      rw [hρ] at hk
      have hi := sum_pure_kernel (fun t => productVector (a t) (b t)) _ hk l
      rw [Matrix.star_dotProduct, hi, star_zero]
    · intro k
      have hk := horodeckiTwoFour_partialTranspose_kernel k
      rw [ht] at hk
      have hi := sum_pure_kernel (fun t => productVector (a t) (star (b t))) _ hk l
      rw [Matrix.star_dotProduct, hi, star_zero]
  have hz : horodeckiTwoFour = 0 := by
    rw [hρ]
    apply Finset.sum_eq_zero
    intro l _
    simp [hv l, pure]
  have htrace := horodeckiTwoFour_trace
  rw [hz, Matrix.trace_zero] at htrace
  norm_num at htrace

theorem ppt_incomplete_two_by_four : ¬PPTComplete 2 4 :=
  fun h => horodeckiTwoFour_not_separable (h _ horodeckiTwoFour_PPT)

theorem higher_dimensional_witnesses : HigherDimensionalWitnessTarget :=
  ⟨⟨tilesDensity, ⟨tilesDensity_PPT.1, tilesDensity_trace⟩, tilesDensity_PPT,
    tilesDensity_not_separable⟩, ⟨horodeckiTwoFour,
    ⟨horodeckiTwoFour_PPT.1, horodeckiTwoFour_trace⟩,
    horodeckiTwoFour_PPT, horodeckiTwoFour_not_separable⟩⟩

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
