import RecognitionPhysics.Derivation.Quantum.QubitCurvature

/-!
# A finite qubit frame for any two sharp binary effects

The product of the two reflections is unitary. Pair each spectral row
of that product with its translate by the first reflection. The rows
give a trace-preserving splitting, including on one-dimensional sectors.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax Curvature
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

open scoped Matrix.Norms.L2Operator

theorem spectral_rows [Nonempty O] {W : Matrix O O ℂ} (hW : W ∈ unitary (Matrix O O ℂ)) :
    ∃ (J : Type) (_ : Fintype J) (P : J → Matrix O O ℂ) (z : J → ℂ),
      (∑ j, (P j)ᴴ * P j) = 1 ∧ (∀ j, P j * W = z j • P j) ∧
      ∀ j, star (z j) * z j = 1 := by
  classical
  letI : CStarAlgebra (Matrix O O ℂ) := {}
  letI := (Matrix.finite_spectrum W).fintype
  have hw : IsStarNormal W := ⟨hW.1.trans hW.2.symm⟩
  let f : ↥(spectrum ℂ W) → ℂ → ℂ := fun j x => if x=j.val then 1 else 0
  have hc (g : ℂ → ℂ) : ContinuousOn g (spectrum ℂ W) := (Matrix.finite_spectrum W).continuousOn g
  refine ⟨↥(spectrum ℂ W),inferInstance,fun j => cfc (f j) W,Subtype.val,?_,?_,?_⟩
  · have ht (j : ↥(spectrum ℂ W)) : (cfc (f j) W)ᴴ * cfc (f j) W = cfc (f j) W := by
      change star (cfc (f j) W) * _ = _
      rw [← cfc_star (f j) W, ← cfc_mul _ _ _ (hc _) (hc _)]
      apply cfc_congr
      intro x _
      simp only [f]
      split <;> simp
    simp_rw [ht]
    rw [← cfc_sum_univ f W (fun _ => hc _),← cfc_const_one ℂ W]
    apply cfc_congr
    intro x hx
    simp only [Finset.sum_apply,f]
    rw [Finset.sum_eq_single (⟨x,hx⟩ : ↥(spectrum ℂ W))]
    · simp
    · intro j _ hj
      exact if_neg (fun he => hj (Subtype.ext he.symm))
    · simp
  · intro j
    calc
      _ = cfc (fun x => f j x * x) W := by rw [cfc_mul _ _ _ (hc _) (hc _), cfc_id' ℂ W]
      _ = _ := by
        rw [← cfc_const_mul _ _ _ (hc _)]
        apply cfc_congr
        intro x _
        by_cases h : x=j.val <;> simp [f,h]
  · intro j
    have h := spectrum.norm_eq_one_of_unitary hW j.property
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num


def swap (z : ℂ) : Q := !![0,star z;z,0]

theorem swap_effect {z : ℂ} (hz : star z * z = 1) :
    IsBinaryEffect (positiveProjection (swap z)) := by
  have h : (swap z).IsHermitian := by
    change (swap z)ᴴ = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap]
  have he : swap z * swap z = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap,mul_apply] <;> first | exact hz | exact (mul_comm _ _).trans hz
  refine ⟨projection_posSemidef (positiveProjection_hermitian h)
    (positiveProjection_idempotent he),?_⟩
  rw [←eq_sub_iff_add_eq'.mpr (projections_add (swap z))]
  exact projection_posSemidef (negativeProjection_hermitian h) (negativeProjection_idempotent he)

def rows (P R : Matrix O O ℂ) (i : O) : Matrix (Fin 2) O ℂ :=
  (cosine:ℂ) • Matrix.of (fun j => ![P i,R i] j)

omit [DecidableEq O] in
theorem rows_mass (P R : Matrix O O ℂ) :
    (∑ i, (rows P R i)ᴴ * rows P R i) = (1/2:ℂ) • (Pᴴ * P + Rᴴ * R) := by
  have hh : (cosine:ℂ)*cosine=1/2 := by rw [← Complex.ofReal_mul,cosine_sq];norm_num
  ext k l
  simp only [rows,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Fin.sum_univ_two,
    Matrix.smul_apply,of_apply,Matrix.add_apply,smul_eq_mul,star_mul',Complex.conj_ofReal,
    Complex.star_def,Finset.sum_add_distrib,mul_add,Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> simp only [cons_val_zero,cons_val_one]
    <;> rw [←hh] <;> ring

theorem rows_swap {P R U : Matrix O O ℂ} {z : ℂ}
    (hP : P * U = star z • R) (hR : R * U = z • P) (i : O) :
    rows P R i * positiveProjection U = positiveProjection (swap z) * rows P R i := by
  have hh : rows P R i * U = swap z * rows P R i := by
    unfold rows
    rw [Matrix.smul_mul,Matrix.mul_smul]
    congr 1
    ext k l
    fin_cases k
    · simpa [swap,Matrix.mul_apply] using congrFun (congrArg (fun X => X i) hP) l
    · simpa [swap,Matrix.mul_apply] using congrFun (congrArg (fun X => X i) hR) l
  simp only [positiveProjection,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,
    Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,hh]

theorem pair_frame [Nonempty O] {U : Bool → Matrix O O ℂ} (h : ∀ i, (U i).IsHermitian)
    (hs : ∀ i, U i * U i = 1) :
    ∃ (J : Type) (_ : Fintype J) (D : J → Matrix (Fin 2) O ℂ) (F : J → Bool → Q),
      KrausTracePreserving D ∧ (∀ j i, IsBinaryEffect (F j i)) ∧
        ∀ j i, D j * positiveProjection (U i) = F j i * D j := by
  have hu (i : Bool) : U i ∈ unitary (Matrix O O ℂ) := by
    have he : star (U i) = U i := h i
    exact ⟨by rw [he,hs],by rw [he,hs]⟩
  obtain ⟨J,f,P,z,hm,hp,hz⟩ := spectral_rows (mul_mem (hu true) (hu false))
  let R j := P j * U true
  refine ⟨J × O,inferInstance,fun p => rows (P p.1) (R p.1) p.2,
    fun p i => positiveProjection (swap (if i then 1 else z p.1)),?_,?_,?_⟩
  · unfold KrausTracePreserving
    rw [Fintype.sum_prod_type]
    simp_rw [rows_mass]
    have hh (j : J) : (R j)ᴴ * R j = (U true)ᴴ * ((P j)ᴴ * P j) * U true := by
      simp only [R,conjTranspose_mul,Matrix.mul_assoc]
    simp only [hh,← Finset.smul_sum,Finset.sum_add_distrib,← Matrix.sum_mul,← Matrix.mul_sum]
    rw [hm,(h true).eq,Matrix.mul_one,hs]
    module
  · intro p i
    apply swap_effect
    split
    · simp
    · exact hz _
  · rintro ⟨j,k⟩ i
    cases i
    · apply rows_swap
      · have he : R j = z j • (P j * U false) := by
          have hh := congrArg (fun X => X * U false) (hp j)
          simpa only [Matrix.mul_assoc,hs,Matrix.mul_one,Matrix.smul_mul,R] using hh
        change P j * U false = star (z j) • R j
        rw [he,smul_smul,hz,one_smul]
      · simp [R, Matrix.mul_assoc,hp]
    · apply rows_swap
      · simp [R]
      · simp [R,Matrix.mul_assoc,hs]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
