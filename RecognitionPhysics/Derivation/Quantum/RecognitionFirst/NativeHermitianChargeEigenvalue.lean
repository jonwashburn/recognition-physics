import Mathlib.Analysis.Matrix.Spectrum

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeHermitianChargeEigenvalue
open Matrix

theorem hermitian_eigenvalue_coe_re {K : Type*} [Fintype K] [DecidableEq K]
    (Q : Matrix K K ℂ) (hQ : Q.IsHermitian) (q : ℂ) (ψ : K → ℂ)
    (hψ : ψ ≠ 0) (hQψ : Q *ᵥ ψ = q • ψ) : (q.re : ℂ) = q := by
  have hψ' : WithLp.toLp 2 ψ ≠ 0 := by
    intro hz
    apply hψ
    simpa using congrArg WithLp.ofLp hz
  have he : Module.End.HasEigenvector Q.toEuclideanLin q (WithLp.toLp 2 ψ) := by
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hψ'⟩
    simpa [Matrix.toEuclideanLin_apply_piLp_toLp] using
      congrArg (WithLp.toLp 2) hQψ
  have hc := (Matrix.isHermitian_iff_isSymmetric.mp hQ).conj_eigenvalue_eq_self
    (Module.End.hasEigenvalue_of_hasEigenvector he)
  exact RCLike.conj_eq_iff_re.mp hc

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativeHermitianChargeEigenvalue
