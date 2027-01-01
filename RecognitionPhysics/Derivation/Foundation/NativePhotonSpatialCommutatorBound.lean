import RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPointwiseBound

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialCommutatorBound

open NativePhotonUnboundedDirectSum NativePhotonSpatialPosting

variable {ι E : Type*} [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem forward_norm_le (e : ι ≃ ι) (U V : ι → E ≃ₗᵢ[ℂ] E)
    (ψ : Carrier ι E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i v,
      ‖U i (V (e.symm i) v) - V i (U i v)‖ ≤ C * ‖v‖) :
    ‖posting e U (posting (Equiv.refl ι) V ψ) -
        posting (Equiv.refl ι) V (posting e U ψ)‖ ≤ C * ‖ψ‖ := by
  have hpoint := NativePhotonSpatialPointwiseBound.norm_le_of_pointwise
    (posting e U (posting (Equiv.refl ι) V ψ) -
      posting (Equiv.refl ι) V (posting e U ψ))
    (posting e U ψ) hC
  have hresult : ‖posting e U (posting (Equiv.refl ι) V ψ) -
      posting (Equiv.refl ι) V (posting e U ψ)‖ ≤
      C * ‖posting e U ψ‖ := by
    apply hpoint
    intro i
    change ‖U i (V (e.symm i) (ψ (e.symm i))) -
        V i (U i (ψ (e.symm i)))‖ ≤
      C * ‖U i (ψ (e.symm i))‖
    rw [(U i).norm_map]
    exact h i (ψ (e.symm i))
  simpa only [LinearIsometryEquiv.norm_map] using hresult

theorem reverse_norm_le (e : ι ≃ ι) (U V : ι → E ≃ₗᵢ[ℂ] E)
    (ψ : Carrier ι E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i v,
      ‖(U (e i)).symm (V (e i) v) - V i ((U (e i)).symm v)‖ ≤ C * ‖v‖) :
    ‖(posting e U).symm (posting (Equiv.refl ι) V ψ) -
        posting (Equiv.refl ι) V ((posting e U).symm ψ)‖ ≤ C * ‖ψ‖ := by
  have hforward := forward_norm_le e.symm
    (fun i => (U (e i)).symm) V ψ hC
  have hresult := hforward (by
    intro i v
    simpa only [Equiv.symm_symm] using h i v)
  exact hresult

theorem inverse_commutator_norm_le (A F : Carrier ι E ≃ₗᵢ[ℂ] Carrier ι E)
    (ψ : Carrier ι E) {C : ℝ}
    (h : ∀ v, ‖A (F v) - F (A v)‖ ≤ C * ‖v‖) :
    ‖A.symm (F ψ) - F (A.symm ψ)‖ ≤ C * ‖ψ‖ := by
  calc
    ‖A.symm (F ψ) - F (A.symm ψ)‖ =
        ‖A (A.symm (F ψ) - F (A.symm ψ))‖ :=
          (A.norm_map _).symm
    _ = ‖F ψ - A (F (A.symm ψ))‖ := by
      rw [map_sub, A.apply_symm_apply]
    _ = ‖A (F (A.symm ψ)) - F ψ‖ := norm_sub_rev _ _
    _ ≤ C * ‖A.symm ψ‖ := by
      simpa only [A.apply_symm_apply] using h (A.symm ψ)
    _ = C * ‖ψ‖ := by rw [A.symm.norm_map]

end RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialCommutatorBound
