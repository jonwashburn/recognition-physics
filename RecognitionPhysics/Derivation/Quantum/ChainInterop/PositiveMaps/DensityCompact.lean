import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {A : Type*} [Fintype A] [DecidableEq A]

theorem trace_factor_frobenius (H : Operator A) :
    (H * Hᴴ).trace = ((‖H‖ ^ 2 : ℝ) : ℂ) := by
  have he : (H * Hᴴ).trace = ((∑ i, ∑ j, ‖H i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    change H i j * star (H i j) = _
    rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  have hn : ‖H‖ ^ 2 = ∑ i, ∑ j, ‖H i j‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp_rw [Real.rpow_two]
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg _)
  rw [he, hn]

theorem continuous_square_factor :
    Continuous (fun H : Operator A => H * Hᴴ) := by
  refine continuous_matrix fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  fun_prop

theorem density_eq_square_sphere :
    {R : Operator A | Density R} =
      (fun H : Operator A => H * Hᴴ) '' Metric.sphere 0 1 := by
  ext R
  constructor
  · intro hR
    let H := CFC.sqrt R
    have hH : H * Hᴴ = R := by
      rw [(CFC.sqrt_nonneg R).posSemidef.isHermitian,
        CFC.sqrt_mul_sqrt_self R hR.1.nonneg]
    have hn : ‖H‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [← trace_factor_frobenius, hH, hR.2, Complex.ofReal_one]
    refine ⟨H, ?_, hH⟩
    simp only [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg H]
  · rintro ⟨H, hH, rfl⟩
    refine ⟨Matrix.posSemidef_self_mul_conjTranspose H, ?_⟩
    simp only [Metric.mem_sphere, dist_zero_right] at hH
    rw [trace_factor_frobenius, hH]
    norm_num

theorem compact_density : IsCompact {R : Operator A | Density R} := by
  rw [density_eq_square_sphere]
  exact (isCompact_sphere (0 : Operator A) 1).image continuous_square_factor

theorem convex_density : Convex ℝ {R : Operator A | Density R} := by
  intro X hX Y hY a b ha hb hab
  refine ⟨(hX.1.smul ha).add (hY.1.smul hb), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hX.2, hY.2]
  change (a : ℂ) * 1 + (b : ℂ) * 1 = 1
  rw [mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
