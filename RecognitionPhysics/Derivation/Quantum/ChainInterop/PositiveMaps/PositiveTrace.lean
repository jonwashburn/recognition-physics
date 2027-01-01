import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ChoiBlockPositive

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem IsPositive.eq_zero_of_map_one_eq_zero {Φ : OperatorMap A B}
    (hΦ : IsPositive Φ) (h1 : Φ 1 = 0) : Φ = 0 := by
  letI : CStarAlgebra (Operator A) := {}
  letI : CStarAlgebra (Operator B) := {}
  let f : Operator A →ₚ[ℂ] Operator B := PositiveLinearMap.mk₀ Φ
    (fun X hX => (hΦ X hX.posSemidef).nonneg)
  have hz : ∀ X : Operator A, 0 ≤ X → Φ X = 0 := by
    intro X hX
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    have h := f.norm_apply_le_of_nonneg X hX
    change ‖Φ X‖ ≤ ‖Φ 1‖ * ‖X‖ at h
    simpa only [h1, norm_zero, zero_mul] using h
  apply LinearMap.ext
  intro X
  obtain ⟨y,hy,_,hX⟩ := CStarAlgebra.exists_sum_four_nonneg X
  change Φ X = 0
  rw [hX, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, hz (y i) (hy i), smul_zero]

theorem trace_choiMatrix (Φ : OperatorMap A B) :
    (choiMatrix Φ).trace = (Φ 1).trace := by
  have hi : (∑ a : A, Matrix.single a a (1:ℂ)) = (1 : Operator A) := by
    ext a c
    simp [Matrix.sum_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply, ite_and]
  rw [← hi, map_sum, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag, choiMatrix, Fintype.sum_prod_type]

theorem IsPositive.choi_trace_pos_of_ne_zero {Φ : OperatorMap A B}
    (hΦ : IsPositive Φ) (hne : Φ ≠ 0) : 0 < (choiMatrix Φ).trace.re := by
  rw [trace_choiMatrix]
  have hp := hΦ 1 Matrix.PosSemidef.one
  have hn := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  apply lt_of_le_of_ne hn
  intro he
  have ht : (Φ 1).trace = 0 := by
    apply Complex.ext
    · exact he.symm
    · exact (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
  exact hne (hΦ.eq_zero_of_map_one_eq_zero (hp.trace_eq_zero_iff.mp ht))

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
