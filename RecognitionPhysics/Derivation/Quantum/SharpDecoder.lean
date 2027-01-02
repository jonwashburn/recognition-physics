import RecognitionPhysics.Derivation.Quantum.SharpGap

namespace RecognitionPhysics.Derivation.Quantum.SharpRate

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCriterion Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {I O A J N : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] [Fintype J]
  [Fintype N] [DecidableEq N]

private def row (R : Matrix (A × I) O ℂ) (a : A) : Matrix I O ℂ :=
  Matrix.of fun i k => R (a,i) k

/-- Decode into the input and complete on the unused subspace. -/
def decoder (R : Matrix (A × I) O ℂ) (i : I) : A ⊕ O → Matrix I O ℂ
  | .inl a => row R a
  | .inr o => Matrix.single i o (1 : ℂ) * (1 - Rᴴ * R)

omit [DecidableEq A] in
theorem decoder_complete (R : Matrix (A × I) O ℂ) (i : I)
    (hp : Rᴴ * R * (Rᴴ * R) = Rᴴ * R) : KrausTracePreserving (decoder R i) := by
  let P := 1 - Rᴴ * R
  have he : Pᴴ = P := by simp [P, conjTranspose_mul]
  have hq : P * P = P := by simp [P, Matrix.sub_mul, Matrix.mul_sub, hp]
  have hc : (∑ o : O, (Matrix.single i o (1 : ℂ) * P)ᴴ *
      (Matrix.single i o (1 : ℂ) * P)) = P := by
    simp only [conjTranspose_mul, conjTranspose_single, star_one, he]
    simp_rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.single _ _ _),
      Matrix.single_mul_single_same, one_mul]
    rw [← Matrix.mul_sum, ← Matrix.sum_mul, sum_single_diagonal, Matrix.one_mul, hq]
  have h₁ : ∑ a, (row R a)ᴴ * row R a = Rᴴ * R := by
    ext j k
    simp only [row, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, conjTranspose_apply]
  unfold KrausTracePreserving
  rw [Fintype.sum_sum_type]
  simp only [decoder]
  rw [h₁, hc]
  change Rᴴ * R + (1 - Rᴴ * R) = 1
  abel

/-- Kraus blocks of the composite channel. -/
def blocks (B : Matrix (A × I) (A × I) ℂ) (z : A × A) := blockAt B z.1 z.2

omit [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I] [DecidableEq O] in
private theorem block_mul (K : A → Matrix O I ℂ) (R : Matrix (A × I) O ℂ) (a b : A) :
    row R a * K b = blockAt (R * pack K) a b := by
  ext i k
  simp only [row, blockAt, pack, Matrix.of_apply, Matrix.mul_apply]


omit [DecidableEq A] in
theorem decoder_report (K : A → Matrix O I ℂ) (R : Matrix (A × I) O ℂ) (i : I)
    (hr : Rᴴ * R * pack K = pack K) (X : Matrix I I ℂ) :
    krausReport (decoder R i) (krausReport K X) = krausReport (blocks (R * pack K)) X := by
  have h₀ (b : A) : (1 - Rᴴ * R) * K b = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero]
    ext x y
    have he := congrArg (fun M : Matrix O (A × I) ℂ => M x (b,y)) hr
    simpa only [Matrix.mul_apply, pack, Matrix.of_apply] using he.symm
  have comp (D : Matrix I O ℂ) (b : A) :
      D * (K b * X * (K b)ᴴ) * Dᴴ = D * K b * X * (D * K b)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  unfold krausReport
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [decoder, Matrix.mul_sum, Matrix.sum_mul, comp]
  simp only [Matrix.mul_assoc (Matrix.single _ _ _) (1 - Rᴴ * R) (K _), h₀, Matrix.mul_zero, Matrix.zero_mul, Finset.sum_const_zero, add_zero,
    block_mul, blocks]

omit [DecidableEq A] [DecidableEq O] in
theorem blocks_complete (K : A → Matrix O I ℂ) (hk : KrausTracePreserving K)
    (R : Matrix (A × I) O ℂ) (hr : Rᴴ * R * pack K = pack K) :
    KrausTracePreserving (blocks (R * pack K)) := by
  have he : (R * pack K)ᴴ * (R * pack K) = (pack K)ᴴ * pack K := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ, hr]
  have hb (b : A) : ∑ a, (blockAt (R * pack K) a b)ᴴ * blockAt (R * pack K) a b =
      (K b)ᴴ * K b := by
    ext i j
    have h := congrArg (fun M : Matrix (A × I) (A × I) ℂ => M (b,i) (b,j)) he
    simpa only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.sum_apply,
      pack, Matrix.of_apply, blockAt] using h
  unfold KrausTracePreserving
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simpa only [blocks, hb] using hk


private def variation (M X : Matrix I I ℂ) :=
  M * X * Mᴴ + M * X * Mᴴ - Mᴴ * M * X - X * (Mᴴ * M)

private theorem pair_cancel (M X : Matrix I I ℂ) (c : ℂ) :
    variation M X + variation Mᴴ X =
    variation (M - c • 1) X + variation (M - c • 1)ᴴ X := by
  simp only [variation, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    conjTranspose_conjTranspose, star_star, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, Matrix.mul_assoc, mul_comm c]
  abel

/-- The Gram matrix of an arbitrary family of residual Kraus blocks. -/
def gram (D : A → Matrix I I ℂ) := ∑ a, (D a)ᴴ * D a

omit [DecidableEq A] [DecidableEq I] in
private theorem variation_sum (D : A → Matrix I I ℂ) (X : Matrix I I ℂ) :
    ∑ a, variation (D a) X = krausReport D X + krausReport D X -
      gram D * X - X * gram D := by
  simp only [variation, Finset.sum_add_distrib, Finset.sum_sub_distrib, gram,
    Matrix.sum_mul, Matrix.mul_sum, krausReport]

omit [DecidableEq A] [DecidableEq I] in
private theorem variation_swap (D : A × A → Matrix I I ℂ)
    (h : ∀ x, D x.swap = (D x)ᴴ) (X : Matrix I I ℂ) :
    ∑ x, variation (D x)ᴴ X = ∑ x, variation (D x) X := by
  simp_rw [← h]
  exact Equiv.sum_comp (Equiv.prodComm A A) (fun x => variation (D x) X)

omit [DecidableEq A] in
private theorem centered_error (Y D : A × A → Matrix I I ℂ)
    (hy : ∀ x, Y x.swap = (Y x)ᴴ) (hd : ∀ x, D x.swap = (D x)ᴴ)
    (hc : ∀ x, ∃ c : ℂ, D x = Y x - c • 1)
    (ht : KrausTracePreserving Y) (X : Matrix I I ℂ) :
    krausReport Y X + krausReport Y X - X - X =
      krausReport D X + krausReport D X - gram D * X - X * gram D := by
  have he (x : A × A) :
      variation (Y x) X + variation (Y x)ᴴ X =
        variation (D x) X + variation (D x)ᴴ X := by
    obtain ⟨c,h⟩ := hc x
    rw [h, pair_cancel _ _ c]
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => he x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, variation_swap _ hy,
    variation_swap _ hd] at hs
  have h₂ : ∑ x, variation (Y x) X = ∑ x, variation (D x) X := by
    apply_fun (fun M : Matrix I I ℂ => (2 : ℂ)⁻¹ • M) at hs
    simpa only [← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      using hs
  rw [variation_sum, variation_sum, show gram Y = 1 from ht, Matrix.one_mul, Matrix.mul_one] at h₂
  exact h₂


open scoped Kronecker

/-- Traceless blocks of the decoded channel. -/
def deviations (B : Matrix (A × I) (A × I) ℂ) (z : A × A) :=
  residual (blocks B z)

omit [DecidableEq A] [Fintype A] [DecidableEq I] [Fintype I] in
private theorem block_flip (B : Matrix (A × I) (A × I) ℂ) (hb : B.IsHermitian)
    (z : A × A) : blocks B z.swap = (blocks B z)ᴴ := by
  ext i j
  exact congrArg (fun M : Matrix (A × I) (A × I) ℂ => M (z.2,i) (z.1,j)) hb.eq.symm

omit [DecidableEq A] [Fintype A] in
private theorem dev_flip (B : Matrix (A × I) (A × I) ℂ) (hb : B.IsHermitian)
    (z : A × A) : deviations B z.swap = (deviations B z)ᴴ := by
  simp [deviations, residual, block_flip B hb, trace_conjTranspose]

omit [DecidableEq A] [Fintype A] [DecidableEq I] [Fintype I] in
private theorem reference_flip (Y : A × A → Matrix I I ℂ)
    (hy : ∀ z, Y z.swap = (Y z)ᴴ) (d : ℕ) (z : A × A) :
    referenceKraus Y d z.swap = (referenceKraus Y d z)ᴴ := by
  simp only [referenceKraus, Matrix.kronecker, hy, conjTranspose_kronecker, conjTranspose_one]

omit [DecidableEq A] [Fintype A] in
private theorem reference_center (B : Matrix (A × I) (A × I) ℂ) (d : ℕ) (z : A × A) :
    ∃ c : ℂ, referenceKraus (deviations B) d z =
      referenceKraus (blocks B) d z - c • 1 := by
  refine ⟨(blocks B z).trace / (Fintype.card I : ℂ), ?_⟩
  ext ⟨i,r⟩ ⟨k,s⟩
  by_cases h : r = s <;> simp [referenceKraus, deviations, residual, Matrix.one_apply, h]

omit [DecidableEq A] in
theorem reference_variation (B : Matrix (A × I) (A × I) ℂ) (hb : B.IsHermitian)
    (ht : KrausTracePreserving (blocks B)) (d : ℕ)
    (X : Matrix (I × Fin d) (I × Fin d) ℂ) :
    let D := referenceKraus (deviations B) d
    let Y := krausReport (referenceKraus (blocks B) d) X
    Y + Y - X - X = krausReport D X + krausReport D X - gram D * X - X * gram D := by
  classical
  exact centered_error _ _ (reference_flip _ (block_flip B hb) d)
    (reference_flip _ (dev_flip B hb) d) (reference_center B d)
    (referenceKraus_complete _ ht d) X


/-- A single decoder acts on the output alone and gives the same
block representation on every finite reference. -/
theorem decoder_joint (K : A → Matrix O I ℂ) (R : Matrix (A × I) O ℂ) (i : I)
    (hr : Rᴴ * R * pack K = pack K) (d : ℕ)
    (X : Matrix (I × Fin d) (I × Fin d) ℂ) :
    krausReport (referenceKraus (decoder R i) d) (krausReport (referenceKraus K d) X) =
      krausReport (referenceKraus (blocks (R * pack K)) d) X := by
  ext ⟨j,r⟩ ⟨k,s⟩
  have he := reference_slice (decoder R i) d (krausReport (referenceKraus K d) X) r s
  rw [reference_slice K d X r s, decoder_report K R i hr,
    ← reference_slice (blocks (R * pack K)) d X r s] at he
  exact congrFun (congrFun he j) k

end
end RecognitionPhysics.Derivation.Quantum.SharpRate

