import RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointBoundedIntertwiner

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointDirectSumFlow

open NativePhotonUnboundedDirectSum NativeSelfAdjointFlowGroup Filter
open scoped Topology BigOperators ENNReal

variable {ι E : Type*} [DecidableEq ι]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem single_flow (A : ι → E →ₗ.[ℂ] E) (hA : ∀ i, IsSelfAdjoint (A i))
    (i : ι) (x : E) (t : ℝ) :
    unitaryFlow (operator A) (operator_isSelfAdjoint A hA) t (lp.single 2 i x) =
      lp.single 2 i (unitaryFlow (A i) (hA i) t x) := by
  let V : E →L[ℂ] Carrier ι E :=
    lp.singleContinuousLinearMap ℂ (fun _ : ι => E) 2 i
  have hd : ∀ x : (A i).domain, V (x : E) ∈ (operator A).domain := by
    intro x
    exact single_mem_domain A i x
  have hi : ∀ x : (A i).domain,
      operator A ⟨V (x : E), hd x⟩ = V (A i x) := by
    intro x
    exact operator_single A i x
  exact NativeSelfAdjointBoundedIntertwiner.unitaryFlow_intertwines
    (operator A) (A i) (operator_isSelfAdjoint A hA) (hA i) V hd hi t x

theorem single_flow_tendsto {κ : Type*} (l : Filter κ)
    (A : κ → ι → E →ₗ.[ℂ] E) (hA : ∀ n i, IsSelfAdjoint (A n i))
    (B : ι → E →ₗ.[ℂ] E) (hB : ∀ i, IsSelfAdjoint (B i))
    (i : ι) (x : E) (t : ℝ)
    (hlim : Tendsto (fun n => unitaryFlow (A n i) (hA n i) t x) l
      (𝓝 (unitaryFlow (B i) (hB i) t x))) :
    Tendsto (fun n => unitaryFlow (operator (A n))
      (operator_isSelfAdjoint (A n) (hA n)) t (lp.single 2 i x)) l
      (𝓝 (unitaryFlow (operator B) (operator_isSelfAdjoint B hB) t (lp.single 2 i x))) := by
  have h := (lp.isometry_single (E := fun _ : ι => E) (p := 2) i).continuous.tendsto
    (unitaryFlow (B i) (hB i) t x) |>.comp hlim
  have heq : (fun n => unitaryFlow (operator (A n))
      (operator_isSelfAdjoint (A n) (hA n)) t (lp.single 2 i x)) =
      (fun n => lp.single 2 i (unitaryFlow (A n i) (hA n i) t x)) :=
    funext (fun n => single_flow (A n) (hA n) i x t)
  rw [heq, single_flow B hB i x t]
  simpa only [Function.comp_def] using h

theorem full_flow_tendsto {κ : Type*} (l : Filter κ)
    (A : κ → ι → E →ₗ.[ℂ] E) (hA : ∀ n i, IsSelfAdjoint (A n i))
    (B : ι → E →ₗ.[ℂ] E) (hB : ∀ i, IsSelfAdjoint (B i))
    (t : ℝ)
    (hlim : ∀ i x, Tendsto (fun n => unitaryFlow (A n i) (hA n i) t x) l
      (𝓝 (unitaryFlow (B i) (hB i) t x))) (ψ : Carrier ι E) :
    Tendsto (fun n => unitaryFlow (operator (A n))
      (operator_isSelfAdjoint (A n) (hA n)) t ψ) l
      (𝓝 (unitaryFlow (operator B) (operator_isSelfAdjoint B hB) t ψ)) := by
  let U := fun n => unitaryFlow (operator (A n))
    (operator_isSelfAdjoint (A n) (hA n)) t
  let W := unitaryFlow (operator B) (operator_isSelfAdjoint B hB) t
  have hs (s : Finset ι) :
      Tendsto (fun n => U n (∑ i ∈ s, lp.single 2 i (ψ i))) l
        (𝓝 (W (∑ i ∈ s, lp.single 2 i (ψ i)))) := by
    induction s using Finset.induction_on with
    | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : κ => (0 : Carrier ι E)) l (𝓝 0))
    | @insert i s hi ih =>
      have h := single_flow_tendsto l A hA B hB i (ψ i) t (hlim i (ψ i))
      simpa only [Finset.sum_insert hi, map_add] using h.add ih
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hap := (Metric.tendsto_nhds.mp (lp.hasSum_single ENNReal.ofNat_ne_top ψ))
    (ε / 4) (by positivity)
  obtain ⟨s, hsclose⟩ := hap.exists
  have hfinal := (Metric.tendsto_nhds.mp (hs s)) (ε / 2) (by positivity)
  filter_upwards [hfinal] with n hn
  let y : Carrier ι E := ∑ i ∈ s, lp.single 2 i (ψ i)
  have hy : dist ψ y < ε / 4 := by
    rw [dist_comm]
    exact hsclose
  have hU : dist (U n ψ) (U n y) = dist ψ y := (U n).dist_map ψ y
  have hW : dist (W y) (W ψ) = dist y ψ := W.dist_map y ψ
  calc
    dist (U n ψ) (W ψ) ≤ dist (U n ψ) (U n y) + dist (U n y) (W ψ) :=
      dist_triangle _ _ _
    _ ≤ dist (U n ψ) (U n y) + (dist (U n y) (W y) + dist (W y) (W ψ)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ = dist ψ y + (dist (U n y) (W y) + dist y ψ) := by rw [hU, hW]
    _ < ε := by rw [dist_comm y ψ]; linarith

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointDirectSumFlow
