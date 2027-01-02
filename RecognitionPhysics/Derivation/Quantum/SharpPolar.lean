import RecognitionPhysics.Derivation.Quantum.SharpCriterion
import RecognitionPhysics.Consciousness.SupremumConsequentialDecisionRecovery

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

/-- A matrix version of the unnormalized squared Hilbert-Schmidt norm. -/
def energy (X : Matrix O I ℂ) : ℝ := (Xᴴ * X).trace.re

omit [DecidableEq I] [DecidableEq O] in
theorem energy_nonneg (X : Matrix O I ℂ) : 0 ≤ energy X :=
  (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self X).trace_nonneg).1

omit [DecidableEq I] [DecidableEq O] in
theorem energy_zero_iff (X : Matrix O I ℂ) : energy X = 0 ↔ X = 0 := by
  have h := posSemidef_conjTranspose_mul_self X
  constructor
  · intro he
    have h' : (Xᴴ * X).trace = 0 :=
      Complex.ext he (by simpa using (Complex.nonneg_iff.mp h.trace_nonneg).2.symm)
    exact conjTranspose_mul_self_eq_zero.mp (h.trace_eq_zero_iff.mp h')
  · rintro rfl
    simp [energy]

private theorem spectral_inverse (B : Matrix I I ℂ) (hb : B.IsHermitian) :
    ∃ C : Matrix I I ℂ, C.IsHermitian ∧ C * B = B * C ∧ C * B * B = B := by
  let d := fun i => (hb.eigenvalues i : ℂ)
  let U := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hb.eigenvectorUnitary
  let D := diagonal (fun i => (d i)⁻¹)
  have he : B = U (diagonal d) := hb.spectral_theorem
  have hd : D.IsHermitian := isHermitian_diagonal_iff.mpr fun i => by
    simp [IsSelfAdjoint, d]
  refine ⟨U D, ?_, ?_, ?_⟩
  · change star (U D) = U D
    rw [← map_star, star_eq_conjTranspose, hd.eq]
  · rw [he, ← map_mul, ← map_mul]
    simp only [D, diagonal_mul_diagonal, mul_comm]
  · rw [he, ← map_mul, ← map_mul]
    simp only [D, diagonal_mul_diagonal]
    congr 2
    funext i
    by_cases h : d i = 0 <;> simp [h]


omit [DecidableEq O] in
/-- A partial isometry that sends W to its positive square root factor. -/
theorem polar_decoder (W : Matrix O I ℂ) :
    ∃ R : Matrix I O ℂ, (R * W).PosSemidef ∧ Rᴴ * R * W = W ∧
      Rᴴ * R * (Rᴴ * R) = Rᴴ * R := by
  let B := CFC.sqrt (Wᴴ * W)
  have hB : B.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsq : B * B = Wᴴ * W := CFC.sqrt_mul_sqrt_self _
    (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self W))
  obtain ⟨C, hc, hcomm, he⟩ := spectral_inverse B hB.isHermitian
  let R := C * Wᴴ
  have hw : R * W = B := by rw [show R = C * Wᴴ from rfl, Matrix.mul_assoc, ← hsq, ← Matrix.mul_assoc, he]
  have hr : Rᴴ = W * C := by simp only [R, conjTranspose_mul, conjTranspose_conjTranspose, hc.eq]
  have hbc : B * C * B = B := by rw [← hcomm, he]
  have hz : W * (C * B - 1) = 0 := by
    apply conjTranspose_mul_self_eq_zero.mp
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, ← hsq, Matrix.mul_assoc B,
      Matrix.mul_sub, ← Matrix.mul_assoc B, hbc, Matrix.mul_one, sub_self, Matrix.mul_zero,
      Matrix.mul_zero]
  have hp : Rᴴ * R * W = W := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
    rw [Matrix.mul_assoc, hw, hr, Matrix.mul_assoc, hz]
  refine ⟨R, by rwa [hw], hp, ?_⟩
  have hrp : Rᴴ * R * Rᴴ = Rᴴ := calc
    _ = Rᴴ * R * (W * C) := by rw [← hr]
    _ = Rᴴ := by rw [← Matrix.mul_assoc, hp, ← hr]
  rw [← Matrix.mul_assoc, hrp]

set_option maxHeartbeats 500000 in
private theorem energy_commutator (B H S : Matrix I I ℂ) (hb : B.PosSemidef)
    (hh : H.IsHermitian) (hs : S.IsHermitian) :
    energy (S * B - B * S) ≤ 2 * energy (H * B - B * S) := by
  have hb' := hb.isHermitian.eq
  have h : 0 ≤ ((H - S) * B * (H - S) * B).trace.re := by
    have hp := hb.mul_mul_conjTranspose_same (H - S)
    rw [(hh.sub hs).eq] at hp
    exact (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hp hb)).1
  have c (X Y : Matrix I I ℂ) :
      (B * (X * (B * Y))).trace = (X * (B * (Y * B))).trace := by
    rw [trace_mul_comm B, Matrix.mul_assoc, Matrix.mul_assoc]
  have d (X : Matrix I I ℂ) :
      (X * (B * (B * X))).trace = (B * (X * (X * B))).trace := by
    rw [← Matrix.mul_assoc X B, trace_mul_comm (X * B), Matrix.mul_assoc]
  have z : (S * (B * (H * B))).trace = (H * (B * (S * B))).trace := by
    rw [← Matrix.mul_assoc S B, trace_mul_comm (S * B), Matrix.mul_assoc]
  have p := energy_nonneg (H * B - B * H)
  simp only [energy, conjTranspose_sub, conjTranspose_mul, hs.eq, hh.eq, hb',
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, trace_sub, Complex.sub_re,
    c, d, z] at h p ⊢
  linarith only [h,p]

omit [DecidableEq I] [DecidableEq N] in
private theorem contract_decoder (R : Matrix I O ℂ) (hp : Rᴴ * R * (Rᴴ * R) = Rᴴ * R)
    (X : Matrix O N ℂ) : energy (R * X) ≤ energy X := by
  have h := energy_nonneg ((1 - Rᴴ * R) * X)
  have hid : (1 - Rᴴ * R)ᴴ * (1 - Rᴴ * R) = 1 - Rᴴ * R := by
    simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hp]
    abel
  unfold energy at *
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - Rᴴ * R)ᴴ,
    hid, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, trace_sub, Complex.sub_re] at h
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᴴ]
  exact sub_nonneg.mp h


/-- Passing an approximate intertwining identity through the polar decoder
costs at most a factor two in squared Hilbert-Schmidt error. -/
theorem polar_commutator (W : Matrix O I ℂ) (R : Matrix I O ℂ)
    (hb : (R * W).PosSemidef) (hr : Rᴴ * R * W = W)
    (hp : Rᴴ * R * (Rᴴ * R) = Rᴴ * R)
    (T : Matrix O O ℂ) (P : Matrix I I ℂ) (ht : T.IsHermitian) (hs : P.IsHermitian) :
    energy (P * (R * W) - R * W * P) ≤ 2 * energy (T * W - W * P) := by
  have hh : (R * T * Rᴴ).IsHermitian := by
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, ht.eq, Matrix.mul_assoc]
  apply (energy_commutator _ _ _ hb hh hs).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : R * T * Rᴴ * (R * W) - R * W * P = R * (T * W - W * P) := by
    rw [Matrix.mul_assoc (R * T), ← Matrix.mul_assoc Rᴴ, hr, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  rw [he]
  exact contract_decoder R hp _

/-- Concatenation of the Kraus matrices. -/
def pack (K : A → Matrix O I ℂ) : Matrix O (A × I) ℂ :=
  Matrix.of fun o a => K a.1 o a.2

/-- The input-to-input block at position (a,b). -/
def blockAt (B : Matrix (A × I) (A × I) ℂ) (a b : A) : Matrix I I ℂ :=
  Matrix.of fun i k => B (a,i) (b,k)

omit [DecidableEq I] [DecidableEq O] in
private theorem energy_entries (X : Matrix O I ℂ) :
    energy X = ∑ i, ∑ j, (star (X i j) * X i j).re := by
  simp only [energy, Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]

omit [DecidableEq I] [DecidableEq O] [DecidableEq A] in
private theorem energy_pack (K : A → Matrix O I ℂ) :
    energy (pack K) = ∑ a, energy (K a) := by
  simp only [energy_entries, Fintype.sum_prod_type, pack, Matrix.of_apply]
  rw [Finset.sum_comm]

omit [DecidableEq A] [DecidableEq I] in
private theorem energy_blocks (B : Matrix (A × I) (A × I) ℂ) :
    energy B = ∑ a, ∑ b, energy (blockAt B a b) := by
  simp only [energy_entries, Fintype.sum_prod_type, blockAt, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

open scoped Kronecker

omit [Fintype I] [DecidableEq I] [Fintype A] in
private theorem rep_hermitian (P : Matrix I I ℂ) (hp : P.IsHermitian) :
    ((1 : Matrix A A ℂ) ⊗ₖ P).IsHermitian := by
  ext ⟨a,i⟩ ⟨b,k⟩
  have he : star (P k i) = P i k := congrArg (fun M : Matrix I I ℂ => M i k) hp.eq
  change starRingEnd ℂ (P k i) = P i k at he
  by_cases h : a = b <;> simp [eq_comm, h, he]


omit [DecidableEq I] [DecidableEq O] in
private theorem pack_difference (P : Matrix I I ℂ) (F : Matrix O O ℂ)
    (K : A → Matrix O I ℂ) :
    F * pack K - pack K * ((1 : Matrix A A ℂ) ⊗ₖ P) =
    pack (fun a => F * K a - K a * P) := by
  ext o ⟨a,i⟩
  simp [pack, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, ite_mul, Finset.sum_ite_irrel]

omit [DecidableEq I] in
private theorem block_commutator (B : Matrix (A × I) (A × I) ℂ) (a b : A) (P : Matrix I I ℂ) :
    blockAt (((1 : Matrix A A ℂ) ⊗ₖ P) * B - B * ((1 : Matrix A A ℂ) ⊗ₖ P)) a b =
      P * blockAt B a b - blockAt B a b * P := by
  ext i k
  simp [blockAt, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
    mul_ite, ite_mul, Finset.sum_ite_irrel]

/-- A binary readout on the output gives simultaneous control of all
input-to-input blocks, without an output dimension factor. -/
theorem block_estimate (K : A → Matrix O I ℂ) (R : Matrix (A × I) O ℂ)
    (hb : (R * pack K).PosSemidef) (hr : Rᴴ * R * pack K = pack K)
    (hp : Rᴴ * R * (Rᴴ * R) = Rᴴ * R)
    (F : Matrix O O ℂ) (P : Matrix I I ℂ) (hf : F.IsHermitian) (hs : P.IsHermitian) :
    ∑ a, ∑ b, energy (P * blockAt (R * pack K) a b - blockAt (R * pack K) a b * P) ≤
      2 * ∑ a, energy (F * K a - K a * P) := by
  have h := polar_commutator _ _ hb hr hp _ _ hf (rep_hermitian (A := A) P hs)
  simp only [pack_difference, energy_pack, energy_blocks, block_commutator] at h
  exact h

private theorem effect_square {F : Matrix I I ℂ} (hf : IsBinaryEffect F) :
    (F - F * F).PosSemidef := by
  let U := CFC.sqrt F
  have hu : U.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : U * U = F := CFC.sqrt_mul_sqrt_self _ (nonneg_iff_posSemidef.mpr hf.1)
  have h := hf.2.mul_mul_conjTranspose_same U
  rw [hu.isHermitian.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hs,
    show U * F * U = F * F from by simp only [← hs, Matrix.mul_assoc]] at h
  exact h


private theorem single_error (X : Matrix O I ℂ)
    {P Q : Matrix I I ℂ} (hp : P.IsHermitian) (hp₂ : P * P = P) (hpq : P + Q = 1)
    {F : Matrix O O ℂ} (hf : IsBinaryEffect F) :
    energy (F * X - X * P) ≤ ((1 - F) * (X * P * Xᴴ)).trace.re +
      (F * (X * Q * Xᴴ)).trace.re := by
  have he : Q = 1 - P := by rw [← hpq, add_sub_cancel_left]
  have h := (Complex.nonneg_iff.mp
    ((effect_square hf).conjTranspose_mul_mul_same X).trace_nonneg).1
  have h₁ (D : Matrix O O ℂ) (U : Matrix I I ℂ) :
      (D * (X * U * Xᴴ)).trace = (Xᴴ * (D * (X * U))).trace := trace_mul_cycle' _ _ _
  have h₃ (D : Matrix O I ℂ) : (P * (Xᴴ * D)).trace = (Xᴴ * (D * P)).trace := by
    rw [trace_mul_comm P, Matrix.mul_assoc]
  rw [h₁, h₁, he]
  simp only [energy, conjTranspose_sub, conjTranspose_mul, hp.eq, hf.1.isHermitian.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc,
    trace_sub, Complex.sub_re, h₃] at h ⊢
  rw [hp₂]
  linarith only [h]


omit [DecidableEq A] in
private theorem unnormalize (K : A → Matrix O I ℂ)
    {P : Matrix I I ℂ} (hp : P.IsHermitian) (hp₂ : P * P = P) (hn : P ≠ 0)
    (F : Matrix O O ℂ) :
    effectProbability K P F = P.trace.re * effectProbability K (projectorState P) F := by
  classical
  have he : P.trace • projectorState P = P := by
    rw [projectorState, smul_smul, mul_inv_cancel₀ (projection_trace_ne_zero hp hp₂ hn), one_smul]
  have hi := (Complex.nonneg_iff.mp (projection_posSemidef hp hp₂).trace_nonneg).2.symm
  unfold effectProbability
  conv_lhs => rw [← he]
  rw [krausReport_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, hi]
  simp

/-- Larger of the two eigenspace ranks, written as a real trace. -/
def weight (S : Matrix I I ℂ) : ℝ :=
  max (positiveProjection S).trace.re (negativeProjection S).trace.re

omit [DecidableEq A] [Fintype J] in
theorem test_error (K : A → Matrix O I ℂ) (hk : KrausTracePreserving K)
    {S : J → Matrix I I ℂ} (hs : Sharp S) (j : J)
    {F : Matrix O O ℂ} (hf : IsBinaryEffect F) :
    ∑ a, energy (F * K a - K a * positiveProjection (S j)) ≤
      2 * weight (S j) * (1 - guessingSuccess K
        (projectorState (positiveProjection (S j)))
        (projectorState (negativeProjection (S j))) F) := by
  let P := positiveProjection (S j)
  let Q := negativeProjection (S j)
  have hp : P.IsHermitian := positiveProjection_hermitian (hs.hermitian j)
  have hq : Q.IsHermitian := negativeProjection_hermitian (hs.hermitian j)
  have hp₂ : P * P = P := positiveProjection_idempotent (hs.involution j)
  have hq₂ : Q * Q = Q := negativeProjection_idempotent (hs.involution j)
  have ha : P + Q = 1 := projections_add (S j)
  have h₁ : IsDensity (projectorState P) :=
    ⟨projectorState_posSemidef hp hp₂, projectorState_trace hp hp₂ (hs.positive j)⟩
  have h₂ : IsDensity (projectorState Q) :=
    ⟨projectorState_posSemidef hq hq₂, projectorState_trace hq hq₂ (hs.negative j)⟩
  have hbound := Finset.sum_le_sum (s := Finset.univ)
    (fun a _ => single_error (K a) hp hp₂ ha hf)
  rw [Finset.sum_add_distrib] at hbound
  apply hbound.trans
  have sum (E : Matrix O O ℂ) (U : Matrix I I ℂ) :
      ∑ a, (E * (K a * U * (K a)ᴴ)).trace.re = effectProbability K U E := by
    simp only [effectProbability, krausReport, Matrix.mul_sum, trace_sum, Complex.re_sum]
  rw [sum, sum, unnormalize K hp hp₂ (hs.positive j), unnormalize K hq hq₂ (hs.negative j)]

  have h₃ : P.trace.re ≤ weight (S j) := le_max_left _ _
  have h₄ : Q.trace.re ≤ weight (S j) := le_max_right _ _
  apply (add_le_add
    (mul_le_mul_of_nonneg_right h₃ (effectProbability_nonneg K h₁.1 hf.2))
    (mul_le_mul_of_nonneg_right h₄ (effectProbability_nonneg K h₂.1 hf.1))).trans
  unfold guessingSuccess
  rw [effectProbability_complement K hk h₁.2, effectProbability_complement K hk h₂.2]
  dsimp [P, Q]
  exact le_of_eq (by ring)

end
end RecognitionPhysics.Derivation.Quantum.SharpRate
