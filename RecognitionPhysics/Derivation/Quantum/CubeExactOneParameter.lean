import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeCommonUnitaryProductLimit
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.CubeExactOneParameter
open NormedSpace Filter
open RecognitionFirst.NativeCommonUnitaryProductLimit
open scoped Topology
variable {D : Type*} [CStarAlgebra D] [Nontrivial D]

theorem derivative_skew {γ : ℝ → D} {X : D}
    (h0 : γ 0 = 1) (hunit : ∀ t, γ t ∈ unitary D) (hderiv : HasDerivAt γ X 0) :
    X ∈ skewAdjoint D := by
  have hd : HasDerivAt (fun t : ℝ => star (γ t) * γ t) (star X + X) 0 := by
    simpa only [h0, star_one, mul_one, one_mul] using hderiv.star.mul hderiv
  have he : (fun t : ℝ => star (γ t) * γ t) = fun _ => (1 : D) := by
    funext t
    exact (Unitary.mem_iff.mp (hunit t)).1
  rw [he] at hd
  have hsum : star X + X = 0 := hd.unique (hasDerivAt_const (0 : ℝ) (1 : D))
  exact skewAdjoint.mem_iff.mpr ((eq_neg_iff_add_eq_zero).mpr hsum)

theorem one_parameter_power (γ : ℝ → D) (h0 : γ 0 = 1)
    (hadd : ∀ s t : ℝ, γ (s + t) = γ s * γ t) (s : ℝ) (m : ℕ) :
    γ s ^ m = γ ((m : ℝ) * s) := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    rw [pow_succ, ih, ← hadd]
    congr 1
    push_cast
    ring

theorem one_parameter_eq_exp {γ : ℝ → D} {X : D}
    (h0 : γ 0 = 1) (hadd : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (hunit : ∀ t, γ t ∈ unitary D) (hderiv : HasDerivAt γ X 0) (t : ℝ) :
    γ t = exp ℝ (t • X) := by
  have hX := derivative_skew h0 hunit hderiv
  have hg : HasDerivAt (fun s : ℝ => exp ℝ (s • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
  have hnorm : ∀ s, ‖γ s‖ ≤ 1 := fun s => (CStarRing.norm_of_mem_unitary (hunit s)).le
  have hnormexp : ∀ s : ℝ, ‖exp ℝ (s • X)‖ ≤ 1 :=
    fun s => (skew_exponential_norm hX s).le
  have h := contraction_curves_same_limit γ (fun s => exp ℝ (s • X)) X
    (by simpa using h0) hderiv hg hnorm hnormexp t
  have hstep : ∀ m : ℕ, γ (t / ((m : ℝ) + 1)) ^ (m + 1) = γ t := by
    intro m
    rw [one_parameter_power γ h0 hadd]
    congr 1
    push_cast
    field_simp
  simp only [hstep, exponential_step_power] at h
  have hz : ‖γ t - exp ℝ (t • X)‖ = 0 :=
    tendsto_nhds_unique tendsto_const_nhds h
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end RecognitionPhysics.Derivation.Quantum.CubeExactOneParameter
