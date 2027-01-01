import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGroup

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointIsometricFlow

open RecognitionPhysics.Foundation.NativeSelfAdjointResolvent NativeSelfAdjointRegularization
open NativeSelfAdjointFlowLimit NativeSelfAdjointFlowGroup NativeBoundedHamiltonianFlow
open Filter
open scoped Topology

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

section Bounded

omit [CompleteSpace E] [CompleteSpace F] in
theorem power_intertwines (C : E →L[ℂ] E) (D : F →L[ℂ] F)
    (V : F →ₗᵢ[ℂ] E) (h : ∀ x, C (V x) = V (D x)) (n : ℕ) (x : F) :
    (C ^ n) (V x) = V ((D ^ n) x) := by
  induction n with
  | zero => simp only [pow_zero, ContinuousLinearMap.one_apply]
  | succ n ih =>
    simp only [pow_succ', ContinuousLinearMap.mul_apply, ih, h]

theorem exponential_intertwines (C : E →L[ℂ] E) (D : F →L[ℂ] F)
    (V : F →ₗᵢ[ℂ] E) (h : ∀ x, C (V x) = V (D x)) (x : F) :
    NormedSpace.exp ℝ C (V x) = V (NormedSpace.exp ℝ D x) := by
  let L := ContinuousLinearMap.apply ℂ E (V x)
  let R := V.toContinuousLinearMap.comp (ContinuousLinearMap.apply ℂ F x)
  have hl := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) C).map L L.continuous
  have hr := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) D).map R R.continuous
  apply hl.unique
  convert hr using 1
  funext n
  change ((n.factorial : ℝ)⁻¹ • (C ^ n)) (V x) =
    V (((n.factorial : ℝ)⁻¹ • (D ^ n)) x)
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    power_intertwines C D V h]
  exact ((V.restrictScalars ℝ).map_smul _ _).symm

theorem boundedEvolution_intertwines (C : E →L[ℂ] E) (D : F →L[ℂ] F)
    (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
    (V : F →ₗᵢ[ℂ] E) (h : ∀ x, C (V x) = V (D x)) (t : ℝ) (x : F) :
    unitaryEvolution C hC t (V x) = V (unitaryEvolution D hD t x) := by
  apply exponential_intertwines
  intro y
  simp only [generator, ContinuousLinearMap.smul_apply, h]
  rw [show V (t • Complex.I • D y) = t • V (Complex.I • D y) from
    (V.restrictScalars ℝ).map_smul _ _, map_smul]

end Bounded

section Unbounded

variable (A : E →ₗ.[ℂ] E) (B : F →ₗ.[ℂ] F)
  (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (V : F →ₗᵢ[ℂ] E)
  (hdom : ∀ x : B.domain, V (x : F) ∈ A.domain)
  (hinter : ∀ x : B.domain, A ⟨V (x : F), hdom x⟩ = V (B x))

include hdom hinter

theorem resolvent_intertwines (r : ℝ) (hr : r ≠ 0) (x : F) :
    resolvent A hA r hr (V x) = V (resolvent B hB r hr x) := by
  let y := inverseDomain B hB r hr x
  have hy : A ⟨V (y : F), hdom y⟩ +
      (Complex.I * (r : ℂ)) • V (y : F) = V x := by
    rw [hinter, ← map_smul, ← map_add]
    exact congrArg V (shift_resolvent B hB r hr x)
  have hs := resolvent_shift A hA r hr ⟨V (y : F), hdom y⟩
  rw [hy] at hs
  exact hs

theorem regularized_intertwines (r : ℝ) (hr : r ≠ 0) (x : F) :
    regularized A hA r hr (V x) = V (regularized B hB r hr x) := by
  simp only [regularized_apply, map_smul, map_add,
    resolvent_intertwines A B hA hB V hdom hinter]

theorem approximation_intertwines (n : ℕ) (x : F) :
    approximation A hA n (V x) = V (approximation B hB n x) :=
  regularized_intertwines A B hA hB V hdom hinter _ _ x

theorem approximateFlow_intertwines (n : ℕ) (t : ℝ) (x : F) :
    approximateFlow A hA n t (V x) = V (approximateFlow B hB n t x) :=
  boundedEvolution_intertwines _ _ _ _ V
    (approximation_intertwines A B hA hB V hdom hinter n) t x

theorem unitaryFlow_intertwines (t : ℝ) (x : F) :
    unitaryFlow A hA t (V x) = V (unitaryFlow B hB t x) := by
  apply tendsto_nhds_unique (unitaryFlow_tendsto A hA t (V x))
  have h := V.continuous.tendsto (unitaryFlow B hB t x) |>.comp
    (unitaryFlow_tendsto B hB t x)
  simpa only [Function.comp_def, approximateFlow_intertwines A B hA hB V hdom hinter]
    using h

end Unbounded
end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointIsometricFlow
