import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SchurPositivity
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

theorem hermitian_range_iff_kernel_orthogonal {B : Type*}
    [Fintype B] [DecidableEq B] (M : Operator B) (hM : M.IsHermitian)
    (v : B → ℂ) :
    (∃ y, M *ᵥ y = v) ↔ ∀ x, M *ᵥ x = 0 → star x ⬝ᵥ v = 0 := by
  let T := Matrix.toEuclideanLin M
  have hs : T.IsSymmetric := Matrix.isHermitian_iff_isSymmetric.mp hM
  have hr : LinearMap.range T = (LinearMap.ker T)ᗮ := by
    rw [← hs.orthogonal_range]
    exact (Submodule.orthogonal_orthogonal (LinearMap.range T)).symm
  have hc : (∃ y, M *ᵥ y = v) ↔
      WithLp.toLp 2 v ∈ LinearMap.range T := by
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨WithLp.toLp 2 y, ?_⟩
      simp only [T, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, hy]
    · rintro ⟨y, hy⟩
      refine ⟨WithLp.ofLp y, ?_⟩
      simpa only [T, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp] using
        congrArg WithLp.ofLp hy
  rw [hc, hr, Submodule.mem_orthogonal]
  constructor
  · intro h x hx
    have hk : WithLp.toLp 2 x ∈ LinearMap.ker T := by
      change T (WithLp.toLp 2 x) = 0
      simp only [T, Matrix.toEuclideanLin_apply, hx,
        WithLp.toLp_zero]
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
      dotProduct_comm] using
      h (WithLp.toLp 2 x) hk
  · intro h x hx
    have hk : M *ᵥ WithLp.ofLp x = 0 := by
      have he : T x = 0 := hx
      simpa only [T, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_zero] using congrArg WithLp.ofLp he
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
      dotProduct_comm] using
      h (WithLp.ofLp x) hk

theorem PPT.normalized_common_range_iff_kernel_orthogonal {B : Type*}
    [Fintype B] [DecidableEq B]
    {X : Bipartite (Fin 2) B} (hX : PPT X) (h0 : localBlock X 0 0 = 1)
    (t : ℂ) (z : B → ℂ) :
    ((∃ w, X *ᵥ w = productVector (fun a => if a = 0 then 1 else t) z) ∧
      (∃ w, partialTransposeLeft X *ᵥ w =
        productVector (star (fun a => if a = 0 then 1 else t)) z)) ↔
    ((∀ x, (localBlock X 1 1 - (localBlock X 0 1)ᴴ * localBlock X 0 1) *ᵥ x = 0 →
        star x ⬝ᵥ (t • z - (localBlock X 0 1)ᴴ *ᵥ z) = 0) ∧
      (∀ x, (localBlock X 1 1 - localBlock X 0 1 * (localBlock X 0 1)ᴴ) *ᵥ x = 0 →
        star x ⬝ᵥ (star t • z - localBlock X 0 1 *ᵥ z) = 0)) := by
  rw [normalized_common_product_range_iff X h0,
    ← localBlock_adjoint hX.1.1 0 1]
  obtain ⟨hp, hm⟩ := hX.normalized_schur_positivities h0
  rw [hermitian_range_iff_kernel_orthogonal _ hp.1,
    hermitian_range_iff_kernel_orthogonal _ hm.1]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
