import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.FourVectorGram

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem exists_unit_phase (z : ℂ) :
    ∃ p : ℂ, p * star p = 1 ∧ z = (‖z‖ : ℂ) * p := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    refine ⟨z / (‖z‖ : ℂ), ?_, ?_⟩
    · have hp : ‖z / (‖z‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          div_self hn]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
      norm_num
    · field_simp

theorem pure_unit_phase {B : Type*} (p : ℂ) (v : B → ℂ)
    (hp : p * star p = 1) : pure (p • v) = pure v := by
  ext i j
  change (p * v i) * star (p * v j) = v i * star (v j)
  rw [StarMul.star_mul]
  calc
    _ = (p * star p) * (v i * star (v j)) := by ring
    _ = _ := by rw [hp, one_mul]

theorem pairing_unit_phase {B : Type*} [Fintype B]
    (p : ℂ) (v : B → ℂ) (hp : p * star p = 1) :
    star (p • v) ⬝ᵥ (p • v) = star v ⬝ᵥ v := by
  have hs : star (p • v) = star p • star v := by
    ext i
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, StarMul.star_mul, mul_comm]
  rw [hs, smul_dotProduct, dotProduct_smul, smul_smul]
  simp only [mul_comm, hp, one_smul]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
