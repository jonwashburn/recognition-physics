import Mathlib.Analysis.InnerProductSpace.Positive

namespace RecognitionPhysics.QFT.ExchangePositivity

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem involution_eq_id_of_nonneg (A : E →ₗ[ℂ] E)
    (hA : ∀ v, A (A v) = v)
    (hpos : ∀ v, 0 ≤ (inner ℂ (A v) v).re) : A = LinearMap.id := by
  ext v
  have hneg : A (v - A v) = -(v - A v) := by
    rw [map_sub, hA]
    abel
  have hp := hpos (v - A v)
  rw [hneg, inner_neg_left, Complex.neg_re] at hp
  have hn : (inner ℂ (v - A v) (v - A v)).re = ‖v - A v‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [hn] at hp
  have hz : ‖v - A v‖ = 0 := by
    nlinarith [norm_nonneg (v - A v)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

theorem commuting_involutions_eq_of_product_nonneg (S R : E →ₗ[ℂ] E)
    (hS : ∀ v, S (S v) = v) (hR : ∀ v, R (R v) = v)
    (hcomm : ∀ v, S (R v) = R (S v))
    (hpos : ∀ v, 0 ≤ (inner ℂ (S (R v)) v).re) : S = R := by
  have hinv : ∀ v, (S.comp R) ((S.comp R) v) = v := by
    intro v
    change S (R (S (R v))) = v
    rw [← hcomm (R v), hR, hS]
  have hid := involution_eq_id_of_nonneg (S.comp R) hinv hpos
  ext v
  have hv := LinearMap.congr_fun hid (R v)
  simpa only [LinearMap.comp_apply, LinearMap.id_apply, hR] using hv

theorem involution_eq_id_of_adjoint_square [FiniteDimensional ℂ E]
    (A B : E →ₗ[ℂ] E) (hA : ∀ v, A (A v) = v)
    (hsew : A = B.adjoint.comp B) : A = LinearMap.id := by
  apply involution_eq_id_of_nonneg A hA
  intro v
  rw [hsew, LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  change 0 ≤ RCLike.re (inner ℂ (B v) (B v))
  exact inner_self_nonneg

end RecognitionPhysics.QFT.ExchangePositivity
