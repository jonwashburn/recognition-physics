import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeBoundedHamiltonianFlow

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def generator (B : E →L[ℂ] E) : E →L[ℂ] E := Complex.I • B

def evolution (B : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ℝ (t • generator B)

omit [CompleteSpace E] in
theorem evolution_zero (B : E →L[ℂ] E) : evolution B 0 = 1 := by
  rw [evolution, zero_smul, NormedSpace.exp_zero]

theorem evolution_add (B : E →L[ℂ] E) (s t : ℝ) :
    evolution B (s + t) = evolution B s * evolution B t := by
  unfold evolution
  rw [add_smul]
  apply NormedSpace.exp_add_of_commute
  show (s • generator B) * (t • generator B) = (t • generator B) * (s • generator B)
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm s t]

theorem generator_star (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) :
    star (generator B) = -generator B := by
  simp only [generator, star_smul, Complex.star_def, Complex.conj_I, hB.star_eq, neg_smul]

theorem evolution_unitary (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (t : ℝ) :
    evolution B t ∈ unitary (E →L[ℂ] E) := by
  have hs : star (evolution B t) = evolution B (-t) := by
    rw [evolution, NormedSpace.star_exp (𝕂 := ℝ), star_smul, star_trivial, generator_star B hB]
    congr 1
    rw [smul_neg, neg_smul]
  rw [Unitary.mem_iff, hs, ← evolution_add, ← evolution_add,
    neg_add_cancel, add_neg_cancel, evolution_zero]
  exact ⟨rfl, rfl⟩

theorem evolution_norm (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (t : ℝ) (x : E) :
    ‖evolution B t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (evolution_unitary B hB t) x

theorem evolution_neg_left (B : E →L[ℂ] E) (t : ℝ) (x : E) :
    evolution B (-t) (evolution B t x) = x := by
  change (evolution B (-t) * evolution B t) x = x
  rw [← evolution_add, neg_add_cancel, evolution_zero, ContinuousLinearMap.one_apply]

theorem evolution_neg_right (B : E →L[ℂ] E) (t : ℝ) (x : E) :
    evolution B t (evolution B (-t) x) = x := by
  change (evolution B t * evolution B (-t)) x = x
  rw [← evolution_add, add_neg_cancel, evolution_zero, ContinuousLinearMap.one_apply]

def unitaryEvolution (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun := evolution B t
  invFun := evolution B (-t)
  left_inv := evolution_neg_left B t
  right_inv := evolution_neg_right B t
  map_add' := (evolution B t).map_add
  map_smul' := (evolution B t).map_smul
  norm_map' := evolution_norm B hB t

theorem unitaryEvolution_apply (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (t : ℝ) (x : E) :
    unitaryEvolution B hB t x = evolution B t x := rfl

theorem unitaryEvolution_zero (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (x : E) :
    unitaryEvolution B hB 0 x = x := by
  rw [unitaryEvolution_apply, evolution_zero, ContinuousLinearMap.one_apply]

theorem unitaryEvolution_add (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (s t : ℝ) (x : E) :
    unitaryEvolution B hB (s + t) x = unitaryEvolution B hB s (unitaryEvolution B hB t x) := by
  simp only [unitaryEvolution_apply, evolution_add, ContinuousLinearMap.mul_apply]

theorem evolution_derivative (B : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (evolution B) (generator B * evolution B t) t :=
  hasDerivAt_exp_smul_const' (generator B) t

theorem orbit_derivative (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (t : ℝ) (x : E) :
    HasDerivAt (fun s => unitaryEvolution B hB s x)
      (Complex.I • B (unitaryEvolution B hB t x)) t := by
  simpa only [unitaryEvolution_apply, generator, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mul_apply] using
    (((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      t (evolution_derivative B t))

theorem orbit_continuous (B : E →L[ℂ] E) (hB : IsSelfAdjoint B) (x : E) :
    Continuous (fun t => unitaryEvolution B hB t x) :=
  continuous_iff_continuousAt.mpr fun t => (orbit_derivative B hB t x).continuousAt

end RecognitionPhysics.Derivation.Foundation.NativeBoundedHamiltonianFlow
