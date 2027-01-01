import RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGraphDomainTransport

open NativePhotonUnboundedDirectSum
open scoped ENNReal

theorem bounded_image_memℓp {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (K : E →L[ℂ] F) (x : ι → E) (hx : Memℓp x 2) :
    Memℓp (fun i => K (x i)) 2 := by
  apply memℓp_gen
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum := (hx.summable hp).mul_left (‖K‖ ^ (2 : ℝ≥0∞).toReal)
  apply Summable.of_nonneg_of_le
    (fun i => Real.rpow_nonneg (norm_nonneg (K (x i))) _) ?_ hsum
  intro i
  calc
    ‖K (x i)‖ ^ (2 : ℝ≥0∞).toReal ≤
        (‖K‖ * ‖x i‖) ^ (2 : ℝ≥0∞).toReal :=
      Real.rpow_le_rpow (norm_nonneg _) (K.le_opNorm _) hp.le
    _ = ‖K‖ ^ (2 : ℝ≥0∞).toReal * ‖x i‖ ^ (2 : ℝ≥0∞).toReal :=
      Real.mul_rpow (norm_nonneg _) (norm_nonneg _)

theorem boundedCommutator_graph_domain_iff {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : ι → E →ₗ.[ℂ] E) (e : E ≃ₗᵢ[ℂ] E) (K : E →L[ℂ] E)
    (hd : ∀ i v, e v ∈ (A i).domain ↔ v ∈ (A i).domain)
    (hc : ∀ i v (hv : v ∈ (A i).domain) (hp : e v ∈ (A i).domain),
      A i ⟨e v, hp⟩ = e (A i ⟨v, hv⟩) + K v)
    (x y : Carrier ι E) (hy : ∀ i, y i = e (x i)) :
    y ∈ domain A ↔ x ∈ domain A := by
  have hK := bounded_image_memℓp K (fun i => x i) (lp.memℓp x)
  constructor
  · rintro ⟨hpy, hiy⟩
    have hpx : ∀ i, x i ∈ (A i).domain := by
      intro i
      exact (hd i (x i)).mp (by simpa only [hy i] using hpy i)
    refine ⟨hpx, ?_⟩
    have hback := bounded_image_memℓp
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap
      (fun i => A i ⟨y i, hpy i⟩ - K (x i)) (hiy.sub hK)
    convert hback using 1
    funext i
    apply e.injective
    change e (A i ⟨x i, hpx i⟩) =
      e (e.symm (A i ⟨y i, hpy i⟩ - K (x i)))
    rw [LinearIsometryEquiv.apply_symm_apply]
    have hs : A i ⟨y i, hpy i⟩ = e (A i ⟨x i, hpx i⟩) + K (x i) := by
      simpa only [hy i] using hc i (x i) (hpx i) ((hd i (x i)).mpr (hpx i))
    rw [hs, add_sub_cancel_right]
  · rintro ⟨hpx, hix⟩
    have hpy : ∀ i, y i ∈ (A i).domain := by
      intro i
      simpa only [hy i] using (hd i (x i)).mpr (hpx i)
    refine ⟨hpy, ?_⟩
    have hforward := bounded_image_memℓp
      e.toContinuousLinearEquiv.toContinuousLinearMap
      (fun i => A i ⟨x i, hpx i⟩) hix
    convert hforward.add hK using 1
    funext i
    simpa only [Pi.add_apply, hy i] using
      hc i (x i) (hpx i) ((hd i (x i)).mpr (hpx i))

end RecognitionPhysics.Derivation.Foundation.NativePhotonGraphDomainTransport
