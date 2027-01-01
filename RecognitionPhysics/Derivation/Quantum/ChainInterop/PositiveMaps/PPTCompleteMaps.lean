import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.PositiveTrace
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.DecomposableSeparation

/-!
# The positive partial transpose test

This file works with finite matrix algebras. The two factors and
the order of their coordinates enter the definitions of transpose
and separability. See PositiveMapBoundary for the dimension test.
-/

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
variable {A B : Type*} [Fintype A] [Fintype B]

theorem BlockPositive.trace_mul_separable_nonneg {W R : Bipartite A B}
    (hW : BlockPositive W) (hR : Separable R) : 0 ≤ (W * R).trace.re := by
  have hn : 0 ≤ (R * W).trace := by
    obtain ⟨n,u,v,rfl⟩ := hR
    rw [Matrix.sum_mul, Matrix.trace_sum]
    apply Finset.sum_nonneg
    intro i _
    rw [trace_pure_mul]
    exact hW.2 (u i) (v i)
  rw [Matrix.trace_mul_comm] at hn
  exact (Complex.nonneg_iff.mp hn).1

theorem decomposableChoi_zero : DecomposableChoi (0 : Bipartite A B) :=
  ⟨0,0,Matrix.PosSemidef.zero,Matrix.PosSemidef.zero,by
    ext p q
    simp [partialTransposeLeft]⟩

theorem DecomposableChoi.smul {W : Bipartite A B}
    (hW : DecomposableChoi W) (a : ℂ) (ha : 0 ≤ a) :
    DecomposableChoi (a • W) := by
  obtain ⟨P,Q,hP,hQ,rfl⟩ := hW
  refine ⟨a • P,a • Q,hP.smul ha,hQ.smul ha,?_⟩
  rw [smul_add]
  rfl

theorem isDecomposable_of_PPT_complete [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B]
    (hc : ∀ R : Bipartite A B, PPT R → Separable R)
    {Φ : OperatorMap A B} (hΦ : IsPositive Φ) : IsDecomposable Φ := by
  apply (isDecomposable_iff_choi Φ).mpr
  by_cases hz : Φ = 0
  · have hC : choiMatrix Φ = 0 := by rw [hz]; rfl
    rw [hC]
    exact decomposableChoi_zero
  let C := choiMatrix Φ
  let t := C.trace.re
  have ht : 0 < t := hΦ.choi_trace_pos_of_ne_zero hz
  have htr : C.trace = (t : ℂ) := by
    change C.trace = (C.trace.re : ℂ)
    rw [show C = choiMatrix Φ from rfl, trace_choiMatrix]
    exact positive_trace_real (hΦ 1 Matrix.PosSemidef.one)
  let W := (((t⁻¹ : ℝ) : ℂ) • C)
  have hW : W.IsHermitian := by
    change ((((t⁻¹ : ℝ) : ℂ) • C)ᴴ) = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      hΦ.choi_isHermitian]
  have hWT : W.trace = 1 := by
    rw [show W = (((t⁻¹ : ℝ) : ℂ) • C) from rfl, Matrix.trace_smul, htr]
    change ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1
    exact_mod_cast inv_mul_cancel₀ ht.ne'
  have hdecomp : DecomposableChoi W := by
    by_contra hn
    obtain ⟨R,hR,hneg⟩ := exists_PPT_negative_separator hW hWT hn
    have hp := hΦ.choi_blockPositive.trace_mul_separable_nonneg (hc R hR)
    have hnW : 0 ≤ (W * R).trace.re := by
      rw [show W = (((t⁻¹ : ℝ) : ℂ) • C) from rfl, smul_mul_assoc,
        Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.mpr ht.le) hp
    exact (not_lt_of_ge hnW) hneg
  have heq : (t : ℂ) • W = C := by
    dsimp only [W]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne',
      Complex.ofReal_one, one_smul]
  change DecomposableChoi C
  rw [← heq]
  exact hdecomp.smul (t : ℂ) (by exact_mod_cast ht.le)

theorem allPositiveMapsDecomposable_of_PPTComplete (d e : ℕ)
    (hd : 0 < d) (he : 0 < e) (hc : PPTComplete d e) :
    AllPositiveMapsDecomposable d e := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nonempty (Fin e) := ⟨⟨0,he⟩⟩
  exact fun _ hΦ => isDecomposable_of_PPT_complete hc hΦ

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
