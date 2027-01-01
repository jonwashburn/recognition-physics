import RecognitionPhysics.Derivation.Quantum.SharpMinimum

namespace RecognitionPhysics.Derivation.Quantum.ErasedDecision

open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open SharpCriterion SharpDephasing Matrix
open scoped Matrix ComplexOrder

noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I]

/-- A unit vector in the range of a nonzero projection. -/
theorem unit_range {P : Matrix I I ℂ} (hp : P * P = P) (hn : P ≠ 0) :
    ∃ u : I → ℂ, P *ᵥ u = u ∧ star u ⬝ᵥ u = 1 := by
  obtain ⟨i, j, h⟩ := entry_ne_zero hn
  let x : EuclideanSpace ℂ I := WithLp.toLp 2 (P *ᵥ Pi.single j 1)
  have hx : x ≠ 0 := by
    intro he
    have e := congrArg (fun z : EuclideanSpace ℂ I => z i) he
    simp [x, Matrix.col] at e
    exact h e
  let y : EuclideanSpace ℂ I := (↑‖x‖ : ℂ)⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) hx
  refine ⟨y.ofLp, ?_, ?_⟩
  · change P *ᵥ ((↑‖x‖ : ℂ)⁻¹ • (P *ᵥ Pi.single j 1)) =
      (↑‖x‖ : ℂ)⁻¹ • (P *ᵥ Pi.single j 1)
    rw [mulVec_smul, mulVec_mulVec, hp]
  · rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hy]
    simp

def halfOuter (x : I → ℂ) : Matrix I I ℂ := (2 : ℂ)⁻¹ • vecMulVec x (star x)

structure Pure (X : Matrix I I ℂ) : Prop where
  positive : X.PosSemidef
  trace_one : X.trace = 1
  projection : X * X = X

omit [DecidableEq I] in
theorem halfOuter_pure {x : I → ℂ} (hx : star x ⬝ᵥ x = 2) : Pure (halfOuter x) := by
  constructor
  · exact (posSemidef_vecMulVec_self_star x).smul (inv_nonneg.mpr (by norm_num))
  · rw [halfOuter, trace_smul, trace_vecMulVec, dotProduct_comm, hx]
    norm_num
  · rw [halfOuter, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hx,
      Matrix.vecMulVec_smul, smul_smul, smul_smul, mul_assoc,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), mul_one]

omit [DecidableEq I] in
theorem halfOuter_block {P : Matrix I I ℂ} (hP : P.IsHermitian) (x : I → ℂ) :
    P * halfOuter x * P = halfOuter (P *ᵥ x) := by
  rw [halfOuter, halfOuter, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec,
      Matrix.vecMulVec_mul, Matrix.star_mulVec, hP.eq]

/-- Opposite relative signs define orthogonal pure states. Removing coherence
between the two blocks leaves exactly the same mixture for both signs. -/
theorem erased_pair {P : Matrix I I ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    (hz : P ≠ 0) (ho : P ≠ 1) :
    ∃ X Y : Matrix I I ℂ, Pure X ∧ Pure Y ∧ X * Y = 0 ∧
      krausReport (dephase P) X = krausReport (dephase P) Y := by
  have hQ : (1 - P).IsHermitian := by rw [IsHermitian, conjTranspose_sub, hP.eq, conjTranspose_one]
  obtain ⟨u, hu, hu'⟩ := unit_range hp hz
  obtain ⟨v, hv, hv'⟩ := unit_range (complement_square hp) (sub_ne_zero.mpr (Ne.symm ho))
  have h0 : P *ᵥ v = 0 := by
    rw [← hv, mulVec_mulVec, mul_sub, mul_one, hp, sub_self, zero_mulVec]
  have h1 : (1 - P) *ᵥ u = 0 := by rw [sub_mulVec, one_mulVec, hu, sub_self]
  have huv : star u ⬝ᵥ v = 0 := by
    rw [← hu, star_mulVec, hP.eq, ← dotProduct_mulVec, h0, dotProduct_zero]
  have hvu : star v ⬝ᵥ u = 0 := by
    rw [← hv, star_mulVec, hQ.eq, ← dotProduct_mulVec, h1, dotProduct_zero]
  have hplus : star (u + v) ⬝ᵥ (u + v) = 2 := by
    rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, huv, hvu, hu', hv']
    norm_num
  have hminus : star (u - v) ⬝ᵥ (u - v) = 2 := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, huv, hvu, hu', hv']
    norm_num
  have ho' : star (u + v) ⬝ᵥ (u - v) = 0 := by
    rw [star_add, add_dotProduct, dotProduct_sub, dotProduct_sub, huv, hvu, hu', hv']
    norm_num
  refine ⟨halfOuter (u + v), halfOuter (u - v), halfOuter_pure hplus, halfOuter_pure hminus, ?_, ?_⟩
  · rw [halfOuter, halfOuter, Matrix.smul_mul, Matrix.mul_smul,
      vecMulVec_mul_vecMulVec, ho', zero_smul, vecMulVec_zero, smul_zero, smul_zero]
  · rw [dephase_report hP, dephase_report hP, halfOuter_block hP, halfOuter_block hP,
      halfOuter_block hQ, halfOuter_block hQ]
    simp only [mulVec_add, mulVec_sub, hu, h0, h1, hv, add_zero, sub_zero, zero_add, zero_sub]
    simp [halfOuter]

/-- A binary measurement is perfect on the original pair. -/
theorem best_decision {X Y : Matrix I I ℂ} (hx : Pure X) (hxy : X * Y = 0) :
    X.PosSemidef ∧ (1 - X).PosSemidef ∧ (X * X).trace = 1 ∧ (X * Y).trace = 0 := by
  have hh : (1 - X).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, hx.positive.isHermitian.eq, conjTranspose_one]
  exact ⟨hx.positive, projection_posSemidef hh (complement_square hx.projection),
    by rw [hx.projection, hx.trace_one], by rw [hxy, trace_zero]⟩

theorem equal_priors {A : Type} [Fintype A] [DecidableEq A] {K : A → Matrix I I ℂ}
    (ht : KrausTracePreserving K) {X Y : Matrix I I ℂ} (hx : Pure X)
    (heq : krausReport K X = krausReport K Y) (F : Matrix I I ℂ) :
    ((F * krausReport K X).trace + ((1 - F) * krausReport K Y).trace) / 2 = 1 / 2 := by
  rw [← heq, ← trace_add, ← add_mul, add_comm F, sub_add_cancel, one_mul,
    RecognitionPhysics.Consciousness.FiniteRecoveryChannel.krausReport_trace K ht, hx.trace_one]

/-- An incomplete decision family can leave a perfectly distinguishable
pair indistinguishable. The dephasing map still preserves every listed test. -/
theorem loss_witness [Nonempty I] {S : J → Matrix I I ℂ} (hs : Sharp S)
    (hf : ¬ ForcesRecovery S) :
    ∃ (K : Bool → Matrix I I ℂ) (X Y : Matrix I I ℂ),
      KrausTracePreserving K ∧ PerfectSharpDecisions K S ∧ ¬ FullRecoveryTarget K ∧
      Pure X ∧ Pure Y ∧ X * Y = 0 ∧ krausReport K X = krausReport K Y ∧
      ∀ F : Matrix I I ℂ,
        ((F * krausReport K X).trace + ((1 - F) * krausReport K Y).trace) / 2 = 1 / 2 := by
  obtain ⟨P, hP, hp, hz, ho, ht, hdec, hn⟩ :=
    sharp_counterexample hs (mt (recovery_iff hs).mpr hf)
  obtain ⟨X, Y, hx, hy, hxy, he⟩ := erased_pair hP hp hz ho
  exact ⟨dephase P, X, Y, ht, hdec, hn, hx, hy, hxy, he, equal_priors ht hx he⟩

/-- When there are at most two tests in dimension at least three, a further
binary decision can go from certain success to chance at equal prior weights. -/
theorem pair_loses_decision {k : ℕ} {S : Fin k → Matrix I I ℂ}
    (hd : 3 ≤ Fintype.card I) (hk : k ≤ 2) (hs : Sharp S) :
    ∃ (K : Bool → Matrix I I ℂ) (X Y : Matrix I I ℂ),
      KrausTracePreserving K ∧ PerfectSharpDecisions K S ∧ ¬ FullRecoveryTarget K ∧
      Pure X ∧ Pure Y ∧ (1 - X).PosSemidef ∧ (X * X).trace = 1 ∧ (X * Y).trace = 0 ∧
      krausReport K X = krausReport K Y ∧
      ∀ F : Matrix I I ℂ,
        ((F * krausReport K X).trace + ((1 - F) * krausReport K Y).trace) / 2 = 1 / 2 := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have hf : ¬ ForcesRecovery S := by
    intro h
    have ht := (SharpMinimum.higher_minimum hd).2 (show k ∈ SharpMinimum.sizes I from ⟨S, hs, h⟩)
    omega
  obtain ⟨K, X, Y, ht, hd', hn, hx, hy, he, heq, havg⟩ := loss_witness hs hf
  obtain ⟨_, hp, h₁, h₀⟩ := best_decision hx he
  exact ⟨K, X, Y, ht, hd', hn, hx, hy, hp, h₁, h₀, heq, havg⟩

end
end RecognitionPhysics.Derivation.Quantum.ErasedDecision
