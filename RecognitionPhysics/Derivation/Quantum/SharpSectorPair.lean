import RecognitionPhysics.Derivation.Quantum.SharpSectorGram

/-! # Every binary effect determines two isometries and an overlap -/

namespace RecognitionPhysics.Derivation.Quantum.SectorRecovery

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCoherence ErasedDecision SharpDephasing SharpUpdate SharpRate UnitaryStep Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {I O A B C : Type} [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C]


variable [DecidableEq I] [DecidableEq O] {P : Matrix I I ℂ}
  {K : A → Matrix O I ℂ} {u v : I → ℂ}

def Pair (P : Matrix I I ℂ) (u v : I → ℂ) : Prop :=
  P *ᵥ u = u ∧ P *ᵥ v = 0 ∧ star u ⬝ᵥ u = 1 ∧ star v ⬝ᵥ v = 1

theorem pair_exists (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1) : ∃ u v, Pair P u v := by
  obtain ⟨u,hu,hx⟩ := unit_range hp hn
  obtain ⟨v,hv,hy⟩ := unit_range (complement_square hp) (sub_ne_zero.mpr ho.symm)
  refine ⟨u,v,hu,?_,hx,hy⟩
  rw [← hv,mulVec_mulVec,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,Matrix.zero_mulVec]

omit [DecidableEq I] in
theorem Pair.orthogonal (h : Pair P u v) (hP : P.IsHermitian) :
    star u ⬝ᵥ v = 0 ∧ star v ⬝ᵥ u = 0 := by
  have ht : star u ⬝ᵥ v = 0 := by
    rw [← h.1,Matrix.star_mulVec,hP.eq,← dotProduct_mulVec,h.2.1,dotProduct_zero]
  exact ⟨ht,by rw [Matrix.star_dotProduct,ht,star_zero]⟩

omit [DecidableEq I] in
theorem Pair.pure (h : Pair P u v) (hP : P.IsHermitian) :
    Pure (halfOuter (u+v)) ∧ Pure (halfOuter (u-v)) ∧
      halfOuter (u+v) * halfOuter (u-v) = 0 := by
  obtain ⟨h₁,h₂⟩ := h.orthogonal hP
  have h₃ : star (u+v) ⬝ᵥ (u-v) = 0 := by
    rw [star_add,add_dotProduct,dotProduct_sub,dotProduct_sub,h₁,h₂,h.2.2.1,h.2.2.2]
    norm_num
  refine ⟨halfOuter_pure ?_,halfOuter_pure ?_,?_⟩
  · rw [star_add,add_dotProduct,dotProduct_add,dotProduct_add,h₁,h₂,h.2.2.1,h.2.2.2]
    norm_num
  · rw [star_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,h₁,h₂,h.2.2.1,h.2.2.2]
    norm_num
  · simp only [halfOuter, Matrix.smul_mul, Matrix.mul_smul,vecMulVec_mul_vecMulVec,h₃]
    simp

theorem Pair.forms (h : Pair P u v) (a b : ℂ) :
    star u ⬝ᵥ (a • P + b • (1-P)) *ᵥ u = a ∧
    star v ⬝ᵥ (a • P + b • (1-P)) *ᵥ v = b := by
  simp [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,h.1,h.2.1,
    dotProduct_smul,h.2.2.1,h.2.2.2]

omit [DecidableEq I] [DecidableEq O] in
theorem transport (R S : Matrix B O ℂ) (x y : O → ℂ) :
    star (R *ᵥ y) ⬝ᵥ (S *ᵥ x) = star y ⬝ᵥ (Rᴴ * S) *ᵥ x := by
  rw [Matrix.star_mulVec,← dotProduct_mulVec,mulVec_mulVec]

theorem dilate {G : Matrix O O ℂ} (hg : IsBinaryEffect G) :
    ∃ L R : Matrix (O ⊕ O) O ℂ, Lᴴ * L = 1 ∧ Rᴴ * R = 1 ∧
      Rᴴ * L = G + G - 1 := by
  obtain ⟨C,D,hc,hd⟩ := BornBridge.selectors hg
  refine ⟨fromRows C D,fromRows C (-D),?_,?_,?_⟩ <;>
    simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose,fromCols_mul_fromRows,
      conjTranspose_neg,Matrix.neg_mul, Matrix.mul_neg, hc,hd] <;> abel

def coeff (L : Matrix B O ℂ) (K : A → Matrix O I ℂ) (u : I → ℂ) (t : B × A) :=
  (L *ᵥ (K t.2 *ᵥ u)) t.1

omit [DecidableEq I] [Fintype A] in
theorem coeff_gram {L : Matrix B O ℂ} (hl : Lᴴ * L = 1)
    (K : A → Matrix O I ℂ) (x : I → ℂ) (i j : A) :
    ∑ b, star (coeff L K x (b,i)) * coeff L K x (b,j) =
      star x ⬝ᵥ ((K i)ᴴ * K j) *ᵥ x := by
  change star (L *ᵥ (K i *ᵥ x)) ⬝ᵥ (L *ᵥ (K j *ᵥ x)) = _
  rw [transport,hl,one_mulVec,transport]


theorem coeff_normalized {L : Matrix B O ℂ} (hl : Lᴴ * L = 1)
    (ht : KrausTracePreserving K) (hx : star u ⬝ᵥ u = 1) : Normalized (coeff L K u) := by
  unfold Normalized
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have he (i : A) :
      ∑ b, (coeff L K u (b,i)) * star (coeff L K u (b,i)) =
        star u ⬝ᵥ ((K i)ᴴ * K i) *ᵥ u := by
    simpa only [mul_comm] using coeff_gram hl K u i i
  simp only [he]
  rw [← dotProduct_sum,← Matrix.sum_mulVec,ht,one_mulVec,hx]

def mix (P : Matrix I I ℂ) (a b : B × A → ℂ) (t : B × A) :=
  a t • P + b t • (1-P)

theorem mix_product (hP : P.IsHermitian) (hp : P * P = P) (a b c d : ℂ) :
    (a • P + b • (1-P))ᴴ * (c • P + d • (1-P)) =
      (star a * c) • P + (star b * d) • (1-P) := by
  have h₁ : P * (1-P) = 0 := by rw [Matrix.mul_sub,Matrix.mul_one,hp,sub_self]
  have h₂ : (1-P) * P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hp,sub_self]
  simp only [conjTranspose_add,conjTranspose_smul,hP.eq,(isHermitian_one.sub hP).eq,
    Matrix.mul_add, Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    h₁,h₂,hp,complement_square hp,smul_zero,add_zero,zero_add]
  rw [mul_comm c,mul_comm d]

omit [Fintype A] in
theorem mix_matches (hP : P.IsHermitian) (hp : P * P = P) (h : Pair P u v)
    (hg : SectorGram P K) {L R : Matrix B O ℂ} (hl : Lᴴ * L = 1) (hr : Rᴴ * R = 1) :
    Matches K (mix P (coeff L K u) (coeff R K v)) := by
  intro i j
  obtain ⟨a,b,hab⟩ := hg i j
  simp only [mix,mix_product hP hp,Finset.sum_add_distrib,← Finset.sum_smul,
    coeff_gram hl,coeff_gram hr,hab,(h.forms a b).1,(h.forms a b).2]

end
end RecognitionPhysics.Derivation.Quantum.SectorRecovery
