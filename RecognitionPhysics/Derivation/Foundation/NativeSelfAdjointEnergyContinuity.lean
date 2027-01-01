import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointEnergyContinuity
open NativePhotonCoupledOperator Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def quadraticEnergy (A : E →ₗ.[ℂ] E) (x : A.domain) : ℝ :=
  (inner ℂ (x : E) (A x)).re

theorem energy_difference_formula (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x y : A.domain) :
    inner ℂ (x : E) (A x)-inner ℂ (y : E) (A y)=
      inner ℂ ((x : E)-(y : E)) (A x)+inner ℂ (A y) ((x : E)-(y : E)) := by
  have hs := selfAdjoint_formal A hA y (x-y)
  rw [A.map_sub] at hs
  change inner ℂ (A y) ((x : E)-(y : E))=inner ℂ (y : E) (A x-A y) at hs
  rw [hs]
  simp only [inner_sub_left,inner_sub_right]
  abel

theorem energy_difference_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x y : A.domain) :
    |quadraticEnergy A x-quadraticEnergy A y| ≤
      (‖A x‖+‖A y‖)*‖(x : E)-(y : E)‖ := by
  simp only [quadraticEnergy,← Complex.sub_re,energy_difference_formula A hA x y]
  calc
    _ ≤ ‖inner ℂ ((x : E)-(y : E)) (A x)+inner ℂ (A y) ((x : E)-(y : E))‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖inner ℂ ((x : E)-(y : E)) (A x)‖+‖inner ℂ (A y) ((x : E)-(y : E))‖ :=
      norm_add_le _ _
    _ ≤ ‖(x : E)-(y : E)‖*‖A x‖+‖A y‖*‖(x : E)-(y : E)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = _ := by ring

theorem energy_tendsto_of_generator_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (x : ℕ → A.domain) (y : A.domain) (C : ℝ)
    (hC : ∀ n, ‖A (x n)‖ ≤ C)
    (hx : Tendsto (fun n => (x n : E)) atTop (𝓝 (y : E))) :
    Tendsto (fun n => quadraticEnergy A (x n)) atTop (𝓝 (quadraticEnergy A y)) := by
  have hnonneg : 0 ≤ C := (norm_nonneg (A (x 0))).trans (hC 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hd : 0<C+‖A y‖+1 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hx (ε/(C+‖A y‖+1)) (div_pos hε hd)] with n hn
  rw [dist_eq_norm,Real.norm_eq_abs]
  rw [dist_eq_norm] at hn
  have hb := (energy_difference_bound A hA (x n) y).trans
    (mul_le_mul_of_nonneg_right (add_le_add (hC n) (le_refl ‖A y‖)) (norm_nonneg _))
  have hs := (mul_lt_mul_of_pos_right hn hd)
  rw [div_mul_cancel₀ _ hd.ne'] at hs
  nlinarith [norm_nonneg ((x n : E)-(y : E))]

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointEnergyContinuity
