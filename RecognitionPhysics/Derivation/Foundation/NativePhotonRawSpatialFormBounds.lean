import RecognitionPhysics.Derivation.Foundation.NativePhotonRawSpatialAssembly
import RecognitionPhysics.Derivation.Foundation.NativePhotonFormLowerBound

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawSpatialFormBounds
open NativePhotonPhysicalField NativePhotonRawSpatialAssembly
open scoped InnerProductSpace
set_option autoImplicit false

local instance : NormedSpace ℂ Spatial := inferInstance

theorem transport_form_lower_bound (g : ℝ)
    (U : Fin 3 → Site → Internal ≃ₗᵢ[ℂ] Internal) (ψ : Spatial) :
    -(6 * |g| * ‖ψ‖ ^ 2) ≤ (inner ℂ ψ (transport g U ψ)).re := by
  have hinner : -(inner ℂ ψ (transport g U ψ)).re ≤
      ‖ψ‖ * ‖transport g U ψ‖ := by
    simpa only [inner_neg_right, Complex.neg_re, norm_neg] using
      (re_inner_le_norm (𝕜 := ℂ) ψ (-(transport g U ψ)))
  have hnorm := mul_le_mul_of_nonneg_left
    (transport_norm_le g U ψ) (norm_nonneg ψ)
  nlinarith

theorem source_lower_bound_of_diagonal_bound {CE : ℝ} (hCE : 0 ≤ CE) (g : ℝ)
    (h : Site → Fin 6 → Sector 1) (ell : Site → Fin 6 → ℝ)
    (V : Site → Internal →L[ℂ] Internal)
    (U : Fin 3 → Site → Internal ≃ₗᵢ[ℂ] Internal) (c : ℝ)
    (hD : NativePhotonFormLowerBound.LowerBound (E := Spatial)
      (diagonal hCE g h ell V) (c + 6 * |g|)) :
    NativePhotonFormLowerBound.LowerBound (E := Spatial)
      (source hCE g h ell V U) c := by
  have hT : ∀ v : Spatial, (-(6 * |g|)) * ‖v‖ ^ 2 ≤
      (inner ℂ v (transport g U v)).re := by
    intro v
    simpa only [neg_mul] using transport_form_lower_bound g U v
  have hcancel : (c + 6 * |g|) + (-(6 * |g|)) = c := by ring
  have hb := NativePhotonFormLowerBound.boundedPerturb_lowerBound (E := Spatial)
    (diagonal hCE g h ell V) (transport g U) (c + 6 * |g|) (-(6 * |g|)) hD hT
  rw [hcancel] at hb
  exact hb

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawSpatialFormBounds
