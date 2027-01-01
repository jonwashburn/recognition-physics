import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SeparableSeparation
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.PPTCompleteMaps

/-!
# Positive maps and the size of the two factors

For finite factors with dimensions d and e, each at least two,
every positive map in the stated matrix spaces is decomposable
exactly when d times e is at most six. The proof relates this
question to the completeness of the positive partial transpose
test. The dimensions and the cone conventions matter.
-/

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
variable {A B : Type*} [Fintype A] [Fintype B]

theorem positive_trace_mul_nonneg {N : Type*} [Fintype N] [DecidableEq N]
    {P R : Operator N} (hP : P.PosSemidef) (hR : R.PosSemidef) :
    0 ≤ (P*R).trace := by
  obtain ⟨n,u,rfl⟩ := positive_sum_pure hP
  rw [Matrix.sum_mul, Matrix.trace_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [trace_pure_mul]
  exact hR.dotProduct_mulVec_nonneg (u i)

theorem DecomposableChoi.trace_mul_PPT_nonneg [DecidableEq A] [DecidableEq B]
    {W R : Bipartite A B} (hW : DecomposableChoi W) (hR : PPT R) :
    0 ≤ (W*R).trace.re := by
  obtain ⟨P,Q,hP,hQ,rfl⟩ := hW
  have hp := positive_trace_mul_nonneg hP hR.1
  have hq := positive_trace_mul_nonneg hQ hR.left_positive
  have h : 0 ≤ ((P+partialTransposeLeft Q)*R).trace := by
    rw [Matrix.add_mul, Matrix.trace_add, trace_partialTransposeLeft_mul]
    exact add_nonneg hp hq
  exact (Complex.nonneg_iff.mp h).1

theorem separable_of_PPT_of_positive_decomposable [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B]
    (hAll : ∀ Φ : OperatorMap A B, IsPositive Φ → IsDecomposable Φ)
    {R : Bipartite A B} (hR : PPT R) : Separable R := by
  by_contra hn
  have hz : R ≠ 0 := by
    intro h
    apply hn
    rw [h]
    exact separable_zero A B
  let t := R.trace.re
  have htne : t ≠ 0 := by
    intro he
    apply hz
    apply hR.1.trace_eq_zero_iff.mp
    rw [positive_trace_real hR.1]
    change (t : ℂ) = 0
    rw [he, Complex.ofReal_zero]
  have ht : 0 < t := lt_of_le_of_ne (Complex.nonneg_iff.mp hR.1.trace_nonneg).1
    (Ne.symm htne)
  let N := (((t⁻¹ : ℝ) : ℂ) • R)
  have ha : (0 : ℂ) ≤ ((t⁻¹ : ℝ) : ℂ) := by exact_mod_cast inv_nonneg.mpr ht.le
  have hN : PPT N := by
    refine ⟨hR.1.smul ha,?_⟩
    change ((((t⁻¹ : ℝ) : ℂ) • partialTranspose R)).PosSemidef
    exact hR.2.smul ha
  have hNT : N.trace = 1 := by
    rw [show N = (((t⁻¹ : ℝ) : ℂ) • R) from rfl, Matrix.trace_smul,
      positive_trace_real hR.1]
    change ((t⁻¹ : ℝ) : ℂ) * (t : ℂ) = 1
    exact_mod_cast inv_mul_cancel₀ htne
  have hNnot : ¬Separable N := by
    intro hs
    have hsep := hs.smul t ht.le
    have he : t • N = R := by
      change (t : ℂ) • ((((t⁻¹ : ℝ) : ℂ) • R)) = R
      rw [smul_smul, ←Complex.ofReal_mul, mul_inv_cancel₀ htne,
        Complex.ofReal_one, one_smul]
    rw [he] at hsep
    exact hn hsep
  obtain ⟨W,hW,hneg⟩ :=
    exists_blockPositive_negative_separator hN.1.isHermitian hNT hNnot
  have hmap := hAll (mapFromChoi W) hW.mapFromChoi_positive
  have hdecomp : DecomposableChoi W := by
    have h := (isDecomposable_iff_choi (mapFromChoi W)).mp hmap
    rwa [choiMatrix_mapFromChoi] at h
  exact (not_lt_of_ge (hdecomp.trace_mul_PPT_nonneg hN)) hneg

theorem PPTComplete_of_allPositiveMapsDecomposable (d e : ℕ)
    (hd : 0 < d) (he : 0 < e) (hAll : AllPositiveMapsDecomposable d e) :
    PPTComplete d e := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nonempty (Fin e) := ⟨⟨0,he⟩⟩
  exact fun _ hR => separable_of_PPT_of_positive_decomposable hAll hR

theorem allPositiveMapsDecomposable_iff_PPTComplete (d e : ℕ)
    (hd : 0 < d) (he : 0 < e) :
    AllPositiveMapsDecomposable d e ↔ PPTComplete d e :=
  ⟨PPTComplete_of_allPositiveMapsDecomposable d e hd he,
    allPositiveMapsDecomposable_of_PPTComplete d e hd he⟩

theorem positive_map_boundary : PositiveMapBoundaryTarget := by
  intro d e hd he
  exact (allPositiveMapsDecomposable_iff_PPTComplete d e (by omega) (by omega)).trans
    (ppt_boundary d e hd he)

theorem exists_positive_indecomposable_of_product_gt_six (d e : ℕ)
    (hd : 2 ≤ d) (he : 2 ≤ e) (hgt : 6 < d*e) :
    ∃ Φ : OperatorMap (Fin d) (Fin e), IsPositive Φ ∧ ¬IsDecomposable Φ := by
  classical
  have hn : ¬AllPositiveMapsDecomposable d e := by
    intro h
    exact (not_le_of_gt hgt) ((positive_map_boundary d e hd he).mp h)
  obtain ⟨Φ,hΦ⟩ := not_forall.mp hn
  exact ⟨Φ,(_root_.not_imp.mp hΦ).1,(_root_.not_imp.mp hΦ).2⟩

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
