import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowLimit

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGroup

open Filter NativeSelfAdjointFlowLimit NativeBoundedHamiltonianFlow
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem limitFlow_zero (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (x : E) :
    limitFlow A hA 0 x = x := by
  apply tendsto_nhds_unique (approximateFlow_tendsto A hA 0 x)
  simpa only [approximateFlow, unitaryEvolution_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))

theorem limitFlow_add (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) (x y : E) :
    limitFlow A hA t (x + y) = limitFlow A hA t x + limitFlow A hA t y := by
  apply tendsto_nhds_unique (approximateFlow_tendsto A hA t (x + y))
  simpa only [map_add] using
    (approximateFlow_tendsto A hA t x).add (approximateFlow_tendsto A hA t y)

theorem limitFlow_smul (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) (c : ℂ) (x : E) :
    limitFlow A hA t (c • x) = c • limitFlow A hA t x := by
  apply tendsto_nhds_unique (approximateFlow_tendsto A hA t (c • x))
  simpa only [map_smul] using (approximateFlow_tendsto A hA t x).const_smul c

theorem limitFlow_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) (x : E) :
    ‖limitFlow A hA t x‖ = ‖x‖ := by
  have h := (approximateFlow_tendsto A hA t x).norm
  simp only [(approximateFlow A hA _ t).norm_map] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

theorem approximateFlow_moving (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ)
    {y : ℕ → E} {z : E} (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => approximateFlow A hA n t (y n)) atTop (𝓝 (limitFlow A hA t z)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hδ : 0 < ε / 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.1 hy (ε / 2) hδ,
    Metric.tendsto_nhds.1 (approximateFlow_tendsto A hA t z) (ε / 2) hδ] with n hn hm
  have hd := dist_triangle (approximateFlow A hA n t (y n))
    (approximateFlow A hA n t z) (limitFlow A hA t z)
  rw [(approximateFlow A hA n t).isometry.dist_eq] at hd
  linarith

theorem limitFlow_group (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (s t : ℝ) (x : E) :
    limitFlow A hA (s + t) x = limitFlow A hA s (limitFlow A hA t x) := by
  apply tendsto_nhds_unique (approximateFlow_tendsto A hA (s + t) x)
  have h := approximateFlow_moving A hA s (approximateFlow_tendsto A hA t x)
  simpa only [approximateFlow, unitaryEvolution_add] using h

def unitaryFlow (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun := limitFlow A hA t
  invFun := limitFlow A hA (-t)
  left_inv x := by rw [← limitFlow_group, neg_add_cancel, limitFlow_zero]
  right_inv x := by rw [← limitFlow_group, add_neg_cancel, limitFlow_zero]
  map_add' := limitFlow_add A hA t
  map_smul' := limitFlow_smul A hA t
  norm_map' := limitFlow_norm A hA t

theorem unitaryFlow_apply (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) (x : E) :
    unitaryFlow A hA t x = limitFlow A hA t x := rfl

theorem unitaryFlow_zero (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (x : E) :
    unitaryFlow A hA 0 x = x := limitFlow_zero A hA x

theorem unitaryFlow_add (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (s t : ℝ) (x : E) :
    unitaryFlow A hA (s + t) x = unitaryFlow A hA s (unitaryFlow A hA t x) :=
  limitFlow_group A hA s t x

theorem unitaryFlow_tendsto (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) (x : E) :
    Tendsto (fun n => approximateFlow A hA n t x) atTop (𝓝 (unitaryFlow A hA t x)) :=
  approximateFlow_tendsto A hA t x

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowGroup
