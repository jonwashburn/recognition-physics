import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped BigOperators

namespace RecognitionPhysics.Derivation.Foundation.WilsonIteratedLowEvents

noncomputable def eventMultiplier {Ω ι : Type*} (E : ι → Set Ω) (A : Finset ι) : Ω → ℝ :=
  fun x => (∏ i ∈ A, (E i).indicator (fun _ => (1 : ℝ)) x)

private lemma eventMultiplier_nonneg {Ω ι : Type*}
    (E : ι → Set Ω) (A : Finset ι) (x : Ω) :
    0 ≤ eventMultiplier E A x := by
  unfold eventMultiplier
  exact Finset.prod_nonneg (fun i hi => by
    by_cases hx : x ∈ E i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx])

private lemma eventMultiplier_le_one {Ω ι : Type*}
    (E : ι → Set Ω) (A : Finset ι) (x : Ω) :
    eventMultiplier E A x ≤ 1 := by
  unfold eventMultiplier
  apply Finset.prod_le_one
  · intro i hi
    by_cases hx : x ∈ E i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  · intro i hi
    by_cases hx : x ∈ E i <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]

private lemma eventMultiplier_stronglyMeasurable
    {Ω ι : Type*} [MeasurableSpace Ω]
    (m : MeasurableSpace Ω) (E : ι → Set Ω) (A : Finset ι)
    (hE : ∀ i ∈ A, MeasurableSet[m] (E i)) :
    StronglyMeasurable[m] (eventMultiplier E A) := by
  unfold eventMultiplier
  exact A.stronglyMeasurable_fun_prod (fun i hi =>
    stronglyMeasurable_const.indicator (hE i hi))

private lemma eventMultiplier_integrable_mul
    {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (E : ι → Set Ω) (A : Finset ι) (F : Ω → ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hF : Integrable F μ) :
    Integrable (eventMultiplier E A * F) μ := by
  have hsm : StronglyMeasurable (eventMultiplier E A) :=
    eventMultiplier_stronglyMeasurable (‹MeasurableSpace Ω›) E A (by
      intro i hi
      exact hE i)
  refine hF.norm.mono' (hsm.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
  filter_upwards [] with x
  change ‖eventMultiplier E A x * F x‖ ≤ ‖F x‖
  rw [norm_mul, Real.norm_eq_abs]
  have h0 := eventMultiplier_nonneg E A x
  have h1 := eventMultiplier_le_one E A x
  rw [abs_of_nonneg h0]
  exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg (F x))).trans_eq (one_mul _)

private lemma eventMultiplier_integrable_indicator_mul
    {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (E : ι → Set Ω) (A : Finset ι) (j : ι) (F : Ω → ℝ)
    (hE : ∀ i, MeasurableSet (E i)) (hF : Integrable (eventMultiplier E A * F) μ) :
    Integrable (eventMultiplier E A * (E j).indicator F) μ := by
  have heq : eventMultiplier E A * (E j).indicator F =
      (E j).indicator (eventMultiplier E A * F) := by
    funext x
    by_cases hx : x ∈ E j <;>
      simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx]
  rw [heq]
  exact hF.indicator (hE j)

lemma conditional_face_multiplier
    {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (m : ι → MeasurableSpace Ω)
    (hm : ∀ j, m j ≤ ‹MeasurableSpace Ω›)
    (hsigma : ∀ j, SigmaFinite (μ.trim (hm j)))
    (E : ι → Set Ω) (F : Ω → ℝ) (η : ℝ)
    (hF : Integrable F μ)
    (hE : ∀ j, MeasurableSet (E j))
    {j : ι} {G : Ω → ℝ}
    (hGm : StronglyMeasurable[m j] G)
    (hG_nonneg : ∀ x, 0 ≤ G x)
    (hGF : Integrable (G * F) μ)
    (hGEF : Integrable (G * (E j).indicator F) μ)
    (hface : μ[(E j).indicator F | m j] ≤ᵐ[μ] fun x => η * μ[F | m j] x) :
    (∫ x, G x * (E j).indicator F x ∂μ) ≤
      η * (∫ x, G x * F x ∂μ) := by
  letI : SigmaFinite (μ.trim (hm j)) := hsigma j
  have hEF : Integrable ((E j).indicator F) μ := hF.indicator (hE j)
  have hpE := condExp_mul_of_stronglyMeasurable_left
    (μ := μ) (m := m j) hGm hGEF hEF
  have hpF := condExp_mul_of_stronglyMeasurable_left
    (μ := μ) (m := m j) hGm hGF hF
  have hGCE : Integrable (G * μ[(E j).indicator F | m j]) μ :=
    (integrable_condExp (μ := μ) (m := m j)
      (f := fun y => G y * (E j).indicator F y)).congr hpE
  have hGCF : Integrable (G * μ[F | m j]) μ :=
    (integrable_condExp (μ := μ) (m := m j)
      (f := fun y => G y * F y)).congr hpF
  have hmul :
      (fun x => G x * μ[(E j).indicator F | m j] x) ≤ᵐ[μ]
        (fun x => G x * (η * μ[F | m j] x)) := by
    filter_upwards [hface] with x hx
    exact mul_le_mul_of_nonneg_left hx (hG_nonneg x)
  calc
    (∫ x, G x * (E j).indicator F x ∂μ) =
        ∫ x, (μ[fun y => G y * (E j).indicator F y | m j]) x ∂μ := by
      exact (integral_condExp (μ := μ) (m := m j)
        (f := fun y => G y * (E j).indicator F y) (hm j)).symm
    _ = ∫ x, G x * μ[(E j).indicator F | m j] x ∂μ :=
      integral_congr_ae hpE
    _ ≤ ∫ x, G x * (η * μ[F | m j] x) ∂μ := by
      have hR : Integrable (fun x => G x * (η * μ[F | m j] x)) μ := by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hGCF.const_mul η
      exact integral_mono_ae hGCE hR hmul
    _ = η * (∫ x, G x * μ[F | m j] x ∂μ) := by
      rw [show (fun x => G x * (η * μ[F | m j] x)) =
          (fun x => η * (G x * μ[F | m j] x)) by
            funext x; ring]
      rw [integral_const_mul]
    _ = η * (∫ x, G x * F x ∂μ) := by
      have htotal : (∫ x, G x * F x ∂μ) =
          ∫ x, G x * μ[F | m j] x ∂μ := by
        calc
          (∫ x, G x * F x ∂μ) =
              ∫ x, (μ[fun y => G y * F y | m j]) x ∂μ := by
            exact (integral_condExp (μ := μ) (m := m j)
              (f := fun y => G y * F y) (hm j)).symm
          _ = ∫ x, G x * μ[F | m j] x ∂μ := integral_congr_ae hpF
      exact congrArg (fun z : ℝ => η * z) htotal.symm

theorem iterated_low_event_bound
    {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (m : ι → MeasurableSpace Ω)
    (hm : ∀ j, m j ≤ ‹MeasurableSpace Ω›)
    (hsigma : ∀ j, SigmaFinite (μ.trim (hm j)))
    (E : ι → Set Ω) (F : Ω → ℝ) (η : ℝ)
    (A : Finset ι)
    (hF : Integrable F μ)
    (hF_nonneg : ∀ᵐ x ∂μ, 0 ≤ F x)
    (hE : ∀ j, MeasurableSet (E j))
    (hE_other : ∀ i j, i ≠ j → MeasurableSet[m j] (E i))
    (hface : ∀ j, μ[(E j).indicator F | m j] ≤ᵐ[μ]
      fun x => η * μ[F | m j] x)
    (hη : 0 ≤ η) :
    (∫ x, eventMultiplier E A x * F x ∂μ) ≤
      η ^ A.card * (∫ x, F x ∂μ) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
      change (∫ x, (1 : ℝ) * F x ∂μ) ≤ η ^ 0 * (∫ x, F x ∂μ)
      simp
  | @insert j A hj ih =>
      have hGm : StronglyMeasurable[m j] (eventMultiplier E A) :=
        eventMultiplier_stronglyMeasurable (m j) E A (by
          intro i hi
          exact hE_other i j (by
            intro hij
            subst i
            exact hj hi))
      have hGA : Integrable (eventMultiplier E A * F) μ :=
        eventMultiplier_integrable_mul E A F hE hF
      have hGAF : Integrable (eventMultiplier E A * (E j).indicator F) μ :=
        eventMultiplier_integrable_indicator_mul E A j F hE hGA
      have hstep := conditional_face_multiplier m hm hsigma E F η hF hE
        hGm (fun x => eventMultiplier_nonneg E A x) hGA hGAF (hface j)
      calc
        (∫ x, eventMultiplier E (insert j A) x * F x ∂μ) =
            ∫ x, eventMultiplier E A x * (E j).indicator F x ∂μ := by
              apply integral_congr_ae
              filter_upwards [] with x
              unfold eventMultiplier
              rw [Finset.prod_insert hj]
              by_cases hx : x ∈ E j <;>
                simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, mul_assoc,
                  mul_left_comm, mul_comm]
        _ ≤ η * (∫ x, eventMultiplier E A x * F x ∂μ) := hstep
        _ ≤ η * (η ^ A.card * (∫ x, F x ∂μ)) :=
          mul_le_mul_of_nonneg_left ih hη
        _ = η ^ (insert j A).card * (∫ x, F x ∂μ) := by
          rw [Finset.card_insert_of_not_mem hj]
          ring

end RecognitionPhysics.Derivation.Foundation.WilsonIteratedLowEvents
