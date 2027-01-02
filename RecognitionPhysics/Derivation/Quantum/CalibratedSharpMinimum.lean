import RecognitionPhysics.Derivation.Quantum.SharpMinimum
import RecognitionPhysics.Consciousness.SupremumConsequentialDecisionRecovery

/-!
# Sharp binary tests with restricted access to effects

If some finite channel can reach the ideal score suprema, restricting the
available effects cannot lower the number of tests needed to force recovery.
A counterexample can even match all the output states of a passing channel
on the tested inputs. The Kraus index set is allowed to change.
-/

namespace RecognitionPhysics.Derivation.Quantum.CalibratedSharpMinimum

open RecognitionPhysics.Consciousness
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCriterion SharpDephasing Matrix

noncomputable section

variable {I J O A : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype A]
  {S : J → Matrix I I ℂ} {K : A → Matrix O I ℂ}
  {available : Set (Matrix O O ℂ)} {a c : ℝ}

/-- A test passes at the ideal signed score supremum. The set of effects
may be restricted and need not contain any maximizing effect. -/
def Passes (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (S : J → Matrix I I ℂ) (K : A → Matrix O I ℂ) : Prop :=
  ∀ j, OrientedCalibratedSupremum available a c K
    (projectorState (positiveProjection (S j)))
    (projectorState (negativeProjection (S j)))

/-- At least one channel with the given output space passes. -/
def Feasible (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (S : J → Matrix I I ℂ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (K : A → Matrix O I ℂ),
    KrausTracePreserving K ∧ Passes available a c S K

/-- The output space and the available effects are fixed across channels. -/
def Forces (available : Set (Matrix O O ℂ)) (a c : ℝ)
    (S : J → Matrix I I ℂ) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (K : A → Matrix O I ℂ),
    KrausTracePreserving K → Passes available a c S K → FullRecoveryTarget K

private theorem positive_density (hs : Sharp S) (j : J) :
    IsDensity (projectorState (positiveProjection (S j))) :=
  ⟨projectorState_posSemidef (positiveProjection_hermitian (hs.hermitian j))
      (positiveProjection_idempotent (hs.involution j)),
   projectorState_trace (positiveProjection_hermitian (hs.hermitian j))
      (positiveProjection_idempotent (hs.involution j)) (hs.positive j)⟩

private theorem negative_density (hs : Sharp S) (j : J) :
    IsDensity (projectorState (negativeProjection (S j))) :=
  ⟨projectorState_posSemidef (negativeProjection_hermitian (hs.hermitian j))
      (negativeProjection_idempotent (hs.involution j)),
   projectorState_trace (negativeProjection_hermitian (hs.hermitian j))
      (negativeProjection_idempotent (hs.involution j)) (hs.negative j)⟩

theorem passes_perfect (hs : Sharp S) (ht : KrausTracePreserving K)
    (h : Passes available a c S K) : PerfectSharpDecisions K S :=
  fun j => oriented_calibrated_supremum_perfectlyDistinguished available a c K ht
    (positive_density hs j) (negative_density hs j) (h j)

theorem full_access_iff (hs : Sharp S) (ht : KrausTracePreserving K)
    (hc : c ≠ 0) : Passes Set.univ a c S K ↔ PerfectSharpDecisions K S := by
  refine ⟨passes_perfect hs ht, fun h j => ?_⟩
  obtain ⟨F, hp, hn, hx⟩ := h j
  have he : IsBinaryEffect F := ⟨hp, hn⟩
  have hρ := positive_density hs j
  have hσ := negative_density hs j
  exact ⟨hc, oriented_isLUB_of_perfect_available_guess Set.univ a c K ht hρ hσ
    ⟨F, Set.mem_univ F, he, (guessingSuccess_one_iff K ht hρ hσ he).mpr hx⟩⟩


private def predephase (K : A → Matrix O I ℂ) (P : Matrix I I ℂ)
    (u : Bool × A) : Matrix O I ℂ :=
  K u.2 * dephase P u.1

omit [DecidableEq O] in
private theorem predephase_preserving (ht : KrausTracePreserving K)
    {P : Matrix I I ℂ} (hP : P.IsHermitian) (hp : P * P = P) :
    KrausTracePreserving (predephase K P) := by
  unfold KrausTracePreserving
  rw [Fintype.sum_prod_type, ← dephase_preserving hP hp]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = (dephase P b)ᴴ * (∑ a, (K a)ᴴ * K a) * dephase P b := by
      simp only [predephase, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = _ := by rw [show ∑ a, (K a)ᴴ * K a = 1 from ht, Matrix.mul_one]

omit [Fintype O] [DecidableEq O] in
private theorem predephase_report (K : A → Matrix O I ℂ) (P X : Matrix I I ℂ) :
    krausReport (predephase K P) X = krausReport K (krausReport (dephase P) X) := by
  unfold krausReport
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [predephase, conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

omit [Fintype O] [DecidableEq O] in
private theorem predephase_noninjective (K : A → Matrix O I ℂ)
    {P : Matrix I I ℂ} (hP : P.IsHermitian) (hp : P * P = P)
    (hz : P ≠ 0) (ho : P ≠ 1) :
    ¬ Function.Injective (krausReport (predephase K P)) := by
  obtain ⟨M, hM⟩ := nonzero_cross_block hz (sub_ne_zero.mpr (Ne.symm ho))
  have hleft : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hp, sub_self]
  have hvanish : krausReport (dephase P) (P * M * (1 - P)) = krausReport (dephase P) 0 := by
    rw [dephase_report hP, dephase_report hP]
    have h₁ : P * (P * M * (1 - P)) * P = 0 := by
      rw [mul_assoc, mul_assoc (P * M), hleft, mul_zero, mul_zero]
    have h₂ : (1 - P) * (P * M * (1 - P)) = 0 := by
      rw [← mul_assoc, ← mul_assoc, hleft, zero_mul, zero_mul]
    rw [h₁, h₂, zero_mul, mul_zero, mul_zero, zero_mul, zero_mul]
  intro hi
  apply hM
  apply hi
  rw [predephase_report, predephase_report, hvanish]


omit [DecidableEq O] in
/-- With a nonscalar commutant, every channel has a noninjective alternative
with the same output space and exactly the same outputs on all tested states. -/
theorem indistinguishable_channel [Nonempty I] (hs : Sharp S)
    (h : ¬ ScalarJointCommutant S) (ht : KrausTracePreserving K) :
    ∃ L : Bool × A → Matrix O I ℂ, KrausTracePreserving L ∧
      (∀ j, krausReport L (projectorState (positiveProjection (S j))) =
              krausReport K (projectorState (positiveProjection (S j))) ∧
            krausReport L (projectorState (negativeProjection (S j))) =
              krausReport K (projectorState (negativeProjection (S j)))) ∧
      ¬ Function.Injective (krausReport L) := by
  obtain ⟨P, hP, hp, hz, ho, hcomm⟩ := common_eigenspace hs.hermitian h
  refine ⟨predephase K P, predephase_preserving ht hP hp, ?_,
    predephase_noninjective K hP hp hz ho⟩
  intro j
  constructor
  · rw [predephase_report]
    apply congrArg (krausReport K)
    apply dephase_fixes hP hp
    simp only [projectorState, positiveProjection, Matrix.mul_smul, Matrix.smul_mul,
      mul_add, add_mul, mul_one, one_mul, hcomm]
  · rw [predephase_report]
    apply congrArg (krausReport K)
    apply dephase_fixes hP hp
    simp only [projectorState, negativeProjection, Matrix.mul_smul, Matrix.smul_mul,
      mul_sub, sub_mul, mul_one, one_mul, hcomm]

/-- A restricted test can only certify recovery meaningfully if some channel
passes it. Under this hypothesis the exact same commutant criterion applies. -/
theorem forces_iff [Nonempty I] (hs : Sharp S) (hf : Feasible available a c S) :
    Forces available a c S ↔ ScalarJointCommutant S := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨A', fa, da, L, ht, hd⟩ := hf
    obtain ⟨M, hm, heq, hi⟩ := indistinguishable_channel hs hn ht
    have hpass : Passes available a c S M := by
      intro j
      simpa only [OrientedCalibratedSupremum, orientedScores, orientedScore,
        calibratedScore, guessingSuccess, effectProbability, (heq j).1, (heq j).2] using hd j
    obtain ⟨_, R, _, hr, _⟩ := h M hm hpass
    exact hi (Function.LeftInverse.injective (g := krausReport R) hr)
  · intro h A' fa da L ht hd
    exact (SharpCriterion.recovery_iff hs).mpr h L ht (passes_perfect hs ht hd)

/-- Full access on the original space is feasible for either sign of the
contrast. The projection onto the whole space gives the identity channel. -/
theorem full_access_feasible (hs : Sharp S) (hc : c ≠ 0) :
    Feasible (Set.univ : Set (Matrix I I ℂ)) a c S := by
  have hP : (1 : Matrix I I ℂ).IsHermitian := isHermitian_one
  have hp : (1 : Matrix I I ℂ) * 1 = 1 := mul_one _
  have ht := dephase_preserving hP hp
  exact ⟨Bool, inferInstance, inferInstance, dephase 1, ht, (full_access_iff hs ht hc).mpr
    (dephase_perfect hP hp S hs.hermitian hs.involution hs.positive (fun j => by simp))⟩


/-- Count feasible, recovery-forcing tests. The output space and allowed
effects may be chosen, then stay fixed as the channel varies. -/
def sizes (I : Type) [Fintype I] [DecidableEq I] (a c : ℝ) : Set ℕ :=
  {m | ∃ S : Fin m → Matrix I I ℂ, Sharp S ∧
    ∃ (O : Type) (_ : Fintype O) (_ : DecidableEq O) (available : Set (Matrix O O ℂ)),
      Feasible available a c S ∧ Forces available a c S}

theorem sizes_eq [Nonempty I] (a c : ℝ) (hc : c ≠ 0) :
    sizes I a c = SharpMinimum.sizes I := by
  ext m
  constructor
  · rintro ⟨S, hs, O', fo, de, avail, hf, h⟩
    exact ⟨S, hs, (SharpCriterion.recovery_iff hs).mpr ((forces_iff hs hf).mp h)⟩
  · rintro ⟨S, hs, h⟩
    have hf := full_access_feasible (a := a) hs hc
    exact ⟨S, hs, I, inferInstance, inferInstance, Set.univ, hf,
      (forces_iff hs hf).mpr ((SharpCriterion.recovery_iff hs).mp h)⟩

/-- Restricting effects cannot reduce the minimum for a feasible certificate.
Full access attains it for any offset and any nonzero contrast. -/
theorem exact_minimum (hd : 2 ≤ Fintype.card I) (a c : ℝ) (hc : c ≠ 0) :
    IsLeast (sizes I a c) (if Fintype.card I = 2 then 2 else 3) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  rw [sizes_eq a c hc]
  exact SharpMinimum.exact_minimum hd

end

end RecognitionPhysics.Derivation.Quantum.CalibratedSharpMinimum
