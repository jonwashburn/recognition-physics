import RecognitionPhysics.Derivation.Foundation.NativePhotonWeylScalarDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeylGenerator

open NativePhotonPhysicalField NativePhotonExponentialVector
open NativePhotonStrongWeylContinuity NativePhotonWeylScalarDerivative
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
open MeasureTheory Filter
open scoped InnerProductSpace Topology
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem real_weyl_path_continuous (z : Sector 1) (ψ : Carrier) :
    Continuous (fun t : ℝ => fullWeyl (t • z) ψ) :=
  (fullWeyl_continuous ψ).comp (continuous_id.smul continuous_const)

theorem exponential_weyl_integral (z g : Sector 1) (u : ℝ) :
    (∫ t in 0..u, fullWeyl (t • z) (exponentialAntiField z g)) =
      fullWeyl (u • z) (exponentialVector g) - exponentialVector g := by
  have hc := real_weyl_path_continuous z (exponentialAntiField z g)
  apply sub_eq_zero.mp
  apply exponential_orthogonal_eq_zero
  intro f
  rw [inner_sub_right, inner_sub_right]
  have hi := (innerSL ℂ (exponentialVector f)).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 u)
  change (∫ t in 0..u,
    inner ℂ (exponentialVector f) (fullWeyl (t • z) (exponentialAntiField z g))) =
    inner ℂ (exponentialVector f)
      (∫ t in 0..u, fullWeyl (t • z) (exponentialAntiField z g)) at hi
  rw [← hi]
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => exponential_weyl_generator_hasDerivAt z f g t)
    (((innerSL ℂ (exponentialVector f)).continuous.comp hc).intervalIntegrable 0 u)
  simpa only [zero_smul, fullWeyl_zero] using sub_eq_zero.mpr hf

private theorem derivative_of_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F G : ℝ → E) (hG : Continuous G)
    (h : ∀ x, (∫ t in 0..x, G t) = F x - F 0) (x : ℝ) :
    HasDerivAt F (G x) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 x)
    hG.aestronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  have heq : F = fun y => (∫ t in 0..y, G t) + F 0 := by
    funext y
    rw [h y, sub_add_cancel]
  rw [heq]
  exact hd.add_const _

theorem exponential_weyl_hasDerivAt (z g : Sector 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fullWeyl (s • z) (exponentialVector g))
      (fullWeyl (t • z) (exponentialAntiField z g)) t := by
  apply derivative_of_integral _ _ (real_weyl_path_continuous z _) _ t
  intro u
  simpa only [zero_smul, fullWeyl_zero] using exponential_weyl_integral z g u

open NativePhotonFockOperators

theorem exponentialSpan_le_creation (z : Sector 1) :
    exponentialSpan ≤ (creation z).domain := by
  rw [exponentialSpan_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  exact exponentialVector_mem_creation g z

theorem exponentialSpan_le_annihilation (z : Sector 1) :
    exponentialSpan ≤ (annihilation z).domain := by
  rw [exponentialSpan_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨g, rfl⟩
  exact exponentialVector_mem_annihilation g z

def spanAntiField (z : Sector 1) : exponentialSpan →ₗ[ℂ] Carrier :=
  (creation z).toFun.comp (Submodule.inclusion (exponentialSpan_le_creation z)) -
    (annihilation z).toFun.comp (Submodule.inclusion (exponentialSpan_le_annihilation z))

theorem spanAntiField_generator (z g : Sector 1) :
    spanAntiField z (spanVector g) = exponentialAntiField z g := rfl

theorem spanAntiField_apply (z : Sector 1) (ψ : exponentialSpan) :
    spanAntiField z ψ =
      creation z ⟨(ψ : Carrier), exponentialSpan_le_creation z ψ.property⟩ -
        annihilation z ⟨(ψ : Carrier), exponentialSpan_le_annihilation z ψ.property⟩ := rfl

theorem exponentialSpan_weyl_hasDerivAt (z : Sector 1) (ψ : exponentialSpan) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fullWeyl (s • z) (ψ : Carrier))
      (fullWeyl (t • z) (spanAntiField z ψ)) t := by
  classical
  obtain ⟨a, ha⟩ := ψ.property
  have heq : ψ = Finsupp.linearCombination ℂ spanVector a := by
    apply Subtype.ext
    simpa only [synthesis, Finsupp.linearCombination_apply, Finsupp.sum,
      Submodule.coe_sum, Submodule.coe_smul, spanVector] using ha.symm
  rw [heq]
  have h := HasDerivAt.fun_sum (u := a.support)
    (fun g (_ : g ∈ a.support) => (exponential_weyl_hasDerivAt z g t).const_smul (a g))
  simpa only [Finsupp.linearCombination_apply, Finsupp.sum,
    Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    spanAntiField_generator, spanVector] using h

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeylGenerator
end
