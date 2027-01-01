import RecognitionPhysics.Derivation.Quantum.CubeExactOneParameter
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonClosedControlLie
import Mathlib.Analysis.Calculus.Deriv.Comp

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeExactTangentLie
open NormedSpace CubeExactOneParameter
open RecognitionFirst.NativeCommonClosedControlLie
variable {D : Type*} [CStarAlgebra D] [Nontrivial D]

def tangent (G : Submonoid D) : Submodule ℝ D where
  carrier := {X | ∃ γ : ℝ → D, γ 0 = 1 ∧ (∀ t, γ t ∈ G) ∧ HasStrictDerivAt γ X 0}
  zero_mem' := ⟨fun _ => 1, rfl, fun _ => G.one_mem, hasStrictDerivAt_const 0 1⟩
  add_mem' := by
    rintro X Y ⟨γ, hγ0, hγG, hγ⟩ ⟨δ, hδ0, hδG, hδ⟩
    refine ⟨fun t => γ t * δ t, by simpa only [hγ0, hδ0, one_mul],
      fun t => G.mul_mem (hγG t) (hδG t), ?_⟩
    simpa only [hγ0, hδ0, one_mul, mul_one, add_comm] using hγ.mul hδ
  smul_mem' := by
    rintro c X ⟨γ, hγ0, hγG, hγ⟩
    refine ⟨fun t => γ (c * t), by simpa only [mul_zero] using hγ0,
      fun t => hγG (c * t), ?_⟩
    have hc : HasStrictDerivAt (fun t : ℝ => c * t) c 0 := by
      simpa only [mul_one] using (hasStrictDerivAt_id (0 : ℝ)).const_mul c
    simpa only [Function.comp_def, mul_zero] using
      hγ.scomp_of_eq (0 : ℝ) hc (by simp : (0 : ℝ) = c * 0)

theorem tangent_skew (G : Submonoid D) (hunit : ∀ U ∈ G, U ∈ unitary D)
    {X : D} (hX : X ∈ tangent G) : X ∈ skewAdjoint D := by
  obtain ⟨γ, hγ0, hγG, hγ⟩ := hX
  exact derivative_skew hγ0 (fun t => hunit _ (hγG t)) hγ.hasDerivAt

theorem tangent_conjugate (G : Submonoid D)
    {U X : D} (hU : U ∈ unitary D) (hUG : U ∈ G) (hUsG : star U ∈ G)
    (hX : X ∈ tangent G) : U * X * star U ∈ tangent G := by
  obtain ⟨γ, hγ0, hγG, hγ⟩ := hX
  refine ⟨fun t => U * γ t * star U, ?_,
    fun t => G.mul_mem (G.mul_mem hUG (hγG t)) hUsG, ?_⟩
  · change U * γ 0 * star U = 1
    rw [hγ0, mul_one]
    exact (Unitary.mem_iff.mp hU).2
  · exact (hγ.const_mul U).mul_const (star U)

variable [FiniteDimensional ℝ D]

theorem tangent_bracket (G : Submonoid D)
    (hunit : ∀ U ∈ G, U ∈ unitary D) (hstar : ∀ U ∈ G, star U ∈ G)
    {X Y : D} (hX : X ∈ tangent G) (hY : Y ∈ tangent G) :
    X * Y - Y * X ∈ tangent G := by
  have hXskew := skewAdjoint.mem_iff.mp (tangent_skew G hunit hX)
  obtain ⟨γ, hγ0, hγG, hγ⟩ := hX
  have hd : HasDerivAt (fun t : ℝ => γ t * Y * star (γ t)) (X * Y - Y * X) 0 := by
    simpa only [hγ0, star_one, mul_one, one_mul, hXskew, mul_neg,
      sub_eq_add_neg, add_comm] using (hγ.hasDerivAt.mul_const Y).mul hγ.hasDerivAt.star
  apply derivative_mem (tangent G).closed_of_finiteDimensional hd
  intro t
  exact tangent_conjugate G (hunit _ (hγG t)) (hγG t) (hstar _ (hγG t)) hY

def tangentLie (G : Submonoid D)
    (hunit : ∀ U ∈ G, U ∈ unitary D) (hstar : ∀ U ∈ G, star U ∈ G) :
    LieSubalgebra ℝ D :=
  { tangent G with
    lie_mem' := by
      intro X Y hX hY
      exact tangent_bracket G hunit hstar hX hY }

theorem one_parameter_tangent (G : Submonoid D) {γ : ℝ → D} {X : D}
    (h0 : γ 0 = 1) (hadd : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hunit : ∀ t, γ t ∈ unitary D) (hG : ∀ t, γ t ∈ G)
    (hderiv : HasDerivAt γ X 0) : X ∈ tangent G := by
  refine ⟨γ, h0, hG, ?_⟩
  have he : γ = fun t => exp ℝ (t • X) := funext (one_parameter_eq_exp h0 hadd hunit hderiv)
  rw [he]
  simpa using hasStrictDerivAt_exp_smul_const X (0 : ℝ)

end RecognitionPhysics.Derivation.Quantum.CubeExactTangentLie
