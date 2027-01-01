import RecognitionPhysics.Derivation.Quantum.CubeUnitarySkewChart

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeExactControlChart
open CubeUnitarySkewChart Filter
open scoped Topology
variable {D : Type*} [CStarAlgebra D] [Nontrivial D] [FiniteDimensional ℝ D]

theorem local_reachable_of_strict_parameter (G : Submonoid D)
    (hunit : ∀ U ∈ G, U ∈ unitary D)
    (f : (skewAdjoint.submodule ℝ D) → D)
    (h0 : f 0 = 1) (hG : ∀ x, f x ∈ G)
    (hf : HasStrictFDerivAt f (skewAdjoint.submodule ℝ D).subtypeL 0) :
    ∀ᶠ U in 𝓝 (1 : D), U ∈ unitary D → U ∈ G := by
  let T := skewAdjoint.submodule ℝ D
  let P : D →L[ℝ] T := skewProjection
  let F : T → T := P ∘ f
  have hP1 : P 1 = 0 := by
    apply Subtype.ext
    change (skewAdjointPart ℝ (1 : D) : D) = 0
    simp [skewAdjointPart_apply_coe]
  have hF0 : F 0 = 0 := by dsimp [F]; rw [h0, hP1]
  have hF : HasStrictFDerivAt F (ContinuousLinearMap.id ℝ T) 0 := by
    have hcomp : P.comp (skewAdjoint.submodule ℝ D).subtypeL =
        ContinuousLinearMap.id ℝ T := skewProjection_subtype (D := D)
    have hd := P.hasStrictFDerivAt.comp 0 hf
    rw [hcomp] at hd
    exact hd
  let e : T ≃L[ℝ] T := ContinuousLinearEquiv.refl ℝ T
  have hFe : HasStrictFDerivAt F (e : T →L[ℝ] T) 0 := hF
  let i := hFe.localInverse F e 0
  have hi : Tendsto i (𝓝 (0 : T)) (𝓝 (0 : T)) := by
    simpa only [hF0] using hFe.localInverse_tendsto
  have hinv : ∀ᶠ Y in 𝓝 (0 : T), F (i Y) = Y := by
    simpa only [hF0] using hFe.eventually_right_inverse
  have hfc : ContinuousAt (fun x : T => ‖f x - 1‖) 0 :=
    (hf.hasFDerivAt.continuousAt.sub continuousAt_const).norm
  have hsmall : ∀ᶠ Y in 𝓝 (0 : T), ‖f (i Y) - 1‖ < 1 := by
    have hnear : ∀ᶠ x in 𝓝 (0 : T), ‖f x - 1‖ < 1 :=
      hfc.eventually (isOpen_Iio.mem_nhds (by simp [h0]))
    exact hi.eventually hnear
  have hP : Tendsto P (𝓝 (1 : D)) (𝓝 (0 : T)) := by
    simpa only [hP1] using (P.continuous.continuousAt (x := (1 : D))).tendsto
  have hUclose : ∀ᶠ U in 𝓝 (1 : D), ‖U - 1‖ < 1 := by
    exact (continuousAt_id.sub continuousAt_const).norm.eventually
      (isOpen_Iio.mem_nhds (by simp))
  filter_upwards [hP.eventually hinv, hP.eventually hsmall, hUclose]
    with U hUi hfi hUnear hU
  have hpart : skewAdjointPart ℝ U = skewAdjointPart ℝ (f (i (P U))) := hUi.symm
  have he : U = f (i (P U)) :=
    unitary_skewPart_injective hU (hunit _ (hG _)) hUnear hfi hpart
  rw [he]
  exact hG _

end RecognitionPhysics.Derivation.Quantum.CubeExactControlChart
