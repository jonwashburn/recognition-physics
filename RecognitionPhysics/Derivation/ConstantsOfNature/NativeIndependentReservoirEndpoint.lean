import RecognitionPhysics.Derivation.ConstantsOfNature.NativeIndependentReservoir

noncomputable section
namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeIndependentReservoirEndpoint
open RecognitionPhysics.Derivation.Foundation
open NativePhotonCoupledOperator NativeSelfAdjointFlowGroup
open NativeIndependentReservoir
open scoped InnerProductSpace BigOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def sourceEnergy (A : E →ₗ.[ℂ] E) (x : A.domain) : ℝ :=
  (inner ℂ (x : E) (A x)).re

def ground (x : E) : Space E := WithLp.toLp 2 (fun b => if b then 0 else x)

def groundDomain (A : E →ₗ.[ℂ] E) (x : A.domain) : (sourceLift A).domain :=
  ⟨ground (x : E), by
    intro b
    cases b
    · exact x.property
    · exact A.domain.zero_mem⟩

def freeEvolve (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) : A.domain :=
  ⟨unitaryFlow A hA t (x : E),
    NativeSelfAdjointFlowDomain.unitaryFlow_mem_domain A hA t x⟩

theorem free_sourceEnergy (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) :
    sourceEnergy A (freeEvolve A hA t x) = sourceEnergy A x := by
  unfold sourceEnergy freeEvolve
  rw [NativeSelfAdjointFlowDomain.unitaryFlow_generator_commute]
  exact congrArg Complex.re ((unitaryFlow A hA t).inner_map_map (x : E) (A x))

theorem phase_sourceEnergy (A : E →ₗ.[ℂ] E) (c : ℂ)
    (hc : starRingEnd ℂ c * c = 1) (x : A.domain) :
    sourceEnergy A (c • x) = sourceEnergy A x := by
  unfold sourceEnergy
  rw [A.map_smul]
  change (inner ℂ (c • (x : E)) (c • A x)).re = (inner ℂ (x : E) (A x)).re
  simp only [inner_smul_left, inner_smul_right]
  rw [← mul_assoc, mul_comm c (starRingEnd ℂ c), hc, one_mul]

theorem sourceEnergy_change_eq_commutator (A : E →ₗ.[ℂ] E)
    (B : E ≃ₗᵢ[ℂ] E) (x : A.domain) (hx : B (x : E) ∈ A.domain) :
    sourceEnergy A ⟨B (x : E), hx⟩ - sourceEnergy A x =
      (inner ℂ (B (x : E)) (A ⟨B (x : E), hx⟩ - B (A x))).re := by
  simp only [inner_sub_right, Complex.sub_re, B.inner_map_map]
  rfl

theorem prepared_sourceEnergy (A : E →ₗ.[ℂ] E) (x : A.domain) :
    sourceEnergy (sourceLift A) (preparedDomain A x) = sourceEnergy A x := by
  simp [sourceEnergy, PiLp.inner_apply, sourceLift, preparedDomain, prepare,
    productOperator_apply]

theorem ground_sourceEnergy (A : E →ₗ.[ℂ] E) (x : A.domain) :
    sourceEnergy (sourceLift A) (groundDomain A x) = sourceEnergy A x := by
  simp [sourceEnergy, PiLp.inner_apply, sourceLift, groundDomain, ground,
    productOperator_apply]

theorem ground_reservoirEnergy (omega : ℝ) (x : E) :
    reservoirEnergy omega (ground x) = 0 := by
  rw [reservoirEnergy_formula]
  simp [ground]

theorem ground_interactionEnergy (strength : ℝ) (B : E →L[ℂ] E) (x : E) :
    interactionEnergy strength B (ground x) = 0 := by
  have ht : port true (ground x) = 0 := rfl
  have hz : transfer B (ground x) = 0 := by
    simp only [transfer, ContinuousLinearMap.comp_apply, ht, map_zero]
  simp only [interactionEnergy, interaction, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, inner_smul_right, inner_add_right,
    ContinuousLinearMap.adjoint_inner_right, hz, inner_zero_right,
    inner_zero_left, add_zero, mul_zero, Complex.zero_re]

def TransfersAt (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (B : E ≃ₗᵢ[ℂ] E) (hD : ∀ x : A.domain, B (x : E) ∈ A.domain)
    (omega strength t sourceTime : ℝ) (phase : ℂ) : Prop :=
  ∀ x : A.domain,
    (evolved A hA omega strength t (B : E →L[ℂ] E) (preparedDomain A x) : Space E) =
      ground (phase • (freeEvolve A hA sourceTime ⟨B (x : E), hD x⟩ : E))

theorem transfer_energy_resonance (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (B : E ≃ₗᵢ[ℂ] E) (hD : ∀ x : A.domain, B (x : E) ∈ A.domain)
    (omega strength t sourceTime : ℝ) (phase : ℂ) (hphase : starRingEnd ℂ phase * phase = 1)
    (hT : TransfersAt A hA B hD omega strength t sourceTime phase) (x : A.domain) :
    sourceEnergy A ⟨B (x : E), hD x⟩ - sourceEnergy A x = omega * ‖(x : E)‖^2 := by
  have hy : evolved A hA omega strength t (B : E →L[ℂ] E) (preparedDomain A x) =
      groundDomain A (phase • freeEvolve A hA sourceTime ⟨B (x : E), hD x⟩) :=
    Subtype.ext (hT x)
  have hd := autonomous_debit A hA omega strength t (B : E →L[ℂ] E)
    (preparedDomain A x)
  dsimp only at hd
  change sourceEnergy (sourceLift A) _ - sourceEnergy (sourceLift A) _ = _ at hd
  rw [hy, ground_sourceEnergy, prepared_sourceEnergy,
    phase_sourceEnergy A phase hphase, free_sourceEnergy] at hd
  change _ = (reservoirEnergy omega (prepare (x : E)) -
      reservoirEnergy omega (ground _)) +
    (interactionEnergy strength (B : E →L[ℂ] E) (prepare (x : E)) -
      interactionEnergy strength (B : E →L[ℂ] E) (ground _)) at hd
  simpa only [prepared_reservoirEnergy, ground_reservoirEnergy,
    prepared_interactionEnergy, ground_interactionEnergy, sub_zero, add_zero] using hd

theorem involutive_transfer_gap_zero (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (B : E ≃ₗᵢ[ℂ] E) (hB : Function.Involutive B)
    (hD : ∀ x : A.domain, B (x : E) ∈ A.domain)
    (omega strength t sourceTime : ℝ) (phase : ℂ) (hphase : starRingEnd ℂ phase * phase = 1)
    (hT : TransfersAt A hA B hD omega strength t sourceTime phase)
    (x : A.domain) (hx : (x : E) ≠ 0) : omega = 0 := by
  let bx : A.domain := ⟨B (x : E), hD x⟩
  have h1 := transfer_energy_resonance A hA B hD omega strength t sourceTime phase hphase hT x
  change sourceEnergy A bx - sourceEnergy A x = omega * ‖(x : E)‖^2 at h1
  have h2 := transfer_energy_resonance A hA B hD omega strength t sourceTime phase hphase hT bx
  have hh : (⟨B (bx : E), hD bx⟩ : A.domain) = x := Subtype.ext (hB (x : E))
  have hn : ‖(bx : E)‖ = ‖(x : E)‖ := B.norm_map _
  rw [hh, hn] at h2
  have hp : 0 < ‖(x : E)‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  nlinarith

end RecognitionPhysics.Derivation.Constants.AlphaGenesis.NativeIndependentReservoirEndpoint
