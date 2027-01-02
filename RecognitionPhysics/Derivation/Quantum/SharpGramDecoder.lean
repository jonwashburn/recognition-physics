import RecognitionPhysics.Derivation.Quantum.SharpCoherence

/-! # Equal Gram matrices give a postprocessing on the whole output -/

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


theorem spectral_section [DecidableEq I] (B : Matrix I I ℂ) (hb : B.IsHermitian) :
    ∃ C : Matrix I I ℂ, C.IsHermitian ∧ B * C * B = B := by
  let d := fun i => (hb.eigenvalues i : ℂ)
  let U := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hb.eigenvectorUnitary
  let D := diagonal (fun i => (d i)⁻¹)
  have he : B = U (diagonal d) := hb.spectral_theorem
  have hd : D.IsHermitian := isHermitian_diagonal_iff.mpr fun i => by
    simp [IsSelfAdjoint, d]
  refine ⟨U D, ?_, ?_⟩
  · change star (U D) = U D
    rw [← map_star, star_eq_conjTranspose, hd.eq]
  · rw [he, ← map_mul, ← map_mul]
    simp only [D, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases h : d i = 0 <;> simp [h]

theorem supported (X : Matrix O I ℂ) (B C : Matrix I I ℂ)
    (he : Xᴴ * X = B) (hs : B * C * B = B) : X * C * B = X := by
  apply sub_eq_zero.mp
  apply conjTranspose_mul_self_eq_zero.mp
  have hz : Xᴴ * (X * C * B - X) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, hs, sub_self]
  rw [conjTranspose_sub, Matrix.sub_mul, hz, sub_zero, conjTranspose_mul, conjTranspose_mul,
    Matrix.mul_assoc, Matrix.mul_assoc, hz, Matrix.mul_zero, Matrix.mul_zero]

theorem rearrange [DecidableEq I] (W : Matrix O I ℂ) (D : Matrix B I ℂ)
    (hg : Dᴴ * D = Wᴴ * W) :
    ∃ R : Matrix B O ℂ, R * W = D ∧ Rᴴ * R * W = W ∧ Rᴴ * R * (Rᴴ * R) = Rᴴ * R := by
  let G := Wᴴ * W
  obtain ⟨C,hc,hs⟩ := spectral_section G (posSemidef_conjTranspose_mul_self W).isHermitian
  have hw := supported W G C rfl hs
  have hd := supported D G C hg hs
  let R := D * C * Wᴴ
  have he : Rᴴ * R = W * C * Wᴴ := by
    simp only [R,conjTranspose_mul,conjTranspose_conjTranspose,hc.eq]
    calc
      _ = W * C * (Dᴴ * D) * C * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * C * Wᴴ := by rw [hg,hw]
  refine ⟨R,?_,?_,?_⟩
  · unfold R
    rw [Matrix.mul_assoc]
    exact hd
  · rw [he, Matrix.mul_assoc]
    exact hw
  · rw [he]
    calc
      _ = W * C * G * C * Wᴴ := by simp only [G,Matrix.mul_assoc]
      _ = W * C * Wᴴ := by rw [hw]

def stack (J : B × A → Matrix I I ℂ) : Matrix (B × I) (A × I) ℂ :=
  Matrix.of fun p q => J (p.1,q.1) p.2 q.2

def Matches (K : A → Matrix O I ℂ) (J : B × A → Matrix I I ℂ) : Prop :=
  ∀ i j, ∑ b, (J (b,i))ᴴ * J (b,j) = (K i)ᴴ * K j

omit [Fintype A] in
theorem stack_eq {K : A → Matrix O I ℂ} {J : B × A → Matrix I I ℂ}
    (h : Matches K J) : (stack J)ᴴ * stack J = (pack K)ᴴ * pack K := by
  ext ⟨i,u⟩ ⟨j,v⟩
  have he := congrArg (fun T : Matrix I I ℂ => T u v) (h i j)
  simpa only [stack,pack,Matrix.mul_apply,conjTranspose_apply,Matrix.sum_apply,
    Matrix.of_apply,Fintype.sum_prod_type] using he


/-- A decoder for any rectangular array of target matrices with the
    same Gram entries. It is trace preserving on the entire output. -/
theorem postprocess [DecidableEq O] [DecidableEq I] [DecidableEq A]
    {K : A → Matrix O I ℂ} {J : B × A → Matrix I I ℂ} (i : I) (h : Matches K J) :
    ∃ R : B ⊕ O → Matrix I O ℂ, KrausTracePreserving R ∧
      ∀ X, krausReport R (krausReport K X) = krausReport J X := by
  obtain ⟨R,he,hs,hp⟩ := rearrange (pack K) (stack J) (stack_eq h)
  refine ⟨decoder R i,decoder_complete R i hp,?_⟩
  have hz (a : A) : (1 - Rᴴ * R) * K a = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero]
    ext x y
    have hh := congrArg (fun M : Matrix O (A × I) ℂ => M x (a,y)) hs
    simpa only [Matrix.mul_apply,pack,Matrix.of_apply] using hh.symm
  have hr (b : B) (a : A) : decoder R i (.inl b) * K a = J (b,a) := by
    ext x y
    have hh := congrArg (fun M : Matrix (B × I) (A × I) ℂ => M (b,x) (a,y)) he
    simpa only [Matrix.mul_apply,pack,stack,Matrix.of_apply] using hh
  have h0 (o : O) (a : A) : decoder R i (.inr o) * K a = 0 := by
    rw [decoder,Matrix.mul_assoc,hz,Matrix.mul_zero]
  have comp (D : Matrix I O ℂ) (a : A) (X : Matrix I I ℂ) :
      D * (K a * X * (K a)ᴴ) * Dᴴ = D * K a * X * (D * K a)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  intro X
  unfold krausReport
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Matrix.mul_sum, Matrix.sum_mul, comp,hr,h0,Matrix.zero_mul,
    Finset.sum_const_zero,add_zero]

end
end RecognitionPhysics.Derivation.Quantum.SectorRecovery
