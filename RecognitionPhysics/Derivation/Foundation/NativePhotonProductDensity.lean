import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonProductDensity

open MeasureTheory Set

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {μ : Measure (α × β)} {f : α × β → E}

theorem setIntegral_eq_zero_of_rectangles (hf : Integrable f μ)
    (hrect : ∀ (s : Set α), MeasurableSet s → ∀ (t : Set β), MeasurableSet t →
      ∫ x in s ×ˢ t, f x ∂μ = 0) :
    ∀ s : Set (α × β), MeasurableSet s → ∫ x in s, f x ∂μ = 0 := by
  have hu : ∫ x, f x ∂μ = 0 := by
    simpa only [univ_prod_univ, setIntegral_univ] using hrect univ .univ univ .univ
  refine MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod
    (by simp) ?_ ?_ ?_
  · rintro _ ⟨s, hs, t, ht, rfl⟩
    exact hrect s hs t ht
  · intro s hs ih
    rw [setIntegral_compl hs hf, hu, ih, sub_self]
  · intro s hd hm ih
    rw [integral_iUnion hm hd hf.integrableOn]
    simp only [ih, tsum_zero]

theorem ae_eq_zero_of_rectangles (hf : Integrable f μ)
    (hrect : ∀ (s : Set α), MeasurableSet s → ∀ (t : Set β), MeasurableSet t →
      ∫ x in s ×ˢ t, f x ∂μ = 0) : f =ᵐ[μ] 0 :=
  hf.ae_eq_zero_of_forall_setIntegral_eq_zero
    (fun s hs _ => setIntegral_eq_zero_of_rectangles hf hrect s hs)

end RecognitionPhysics.Derivation.Foundation.NativePhotonProductDensity
