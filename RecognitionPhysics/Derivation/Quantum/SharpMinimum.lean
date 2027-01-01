import RecognitionPhysics.Derivation.Quantum.SharpCriterion
import RecognitionPhysics.Derivation.Quantum.ThreeSharpDecisions

namespace RecognitionPhysics.Derivation.Quantum.SharpMinimum

open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open CommonBlock SharpCriterion SharpDephasing ThreeSharpDecisions
open scoped Matrix

noncomputable section

variable {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
variable {k : ℕ}

/-- Each test uses the normalized positive and negative spectral projections.
The size counts decision problems. It places no bound on sample count. -/
def sizes (I : Type) [Fintype I] [DecidableEq I] : Set ℕ :=
  {m | ∃ S : Fin m → Matrix I I ℂ, Sharp S ∧ ForcesRecovery S}

theorem reindex_sharp (e : I ≃ B) {S : Fin k → Matrix I I ℂ} (hs : Sharp S) :
    Sharp (fun j => Matrix.reindexAlgEquiv ℂ ℂ e (S j)) := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  constructor
  · intro j
    ext a b
    exact congrArg (fun M : Matrix I I ℂ => M (e.symm a) (e.symm b)) (hs.hermitian j).eq
  · intro j
    change f (S j) * f (S j) = _
    rw [← map_mul, hs.involution, map_one]
  · intro j
    have eq : f (positiveProjection (S j)) = positiveProjection (f (S j)) := by
      rw [positiveProjection, positiveProjection, map_smul, map_add, map_one]
    change positiveProjection (f (S j)) ≠ 0
    rw [← eq, ← map_zero f]
    exact fun h => hs.positive j (f.injective h)
  · intro j
    have eq : f (negativeProjection (S j)) = negativeProjection (f (S j)) := by
      rw [negativeProjection, negativeProjection, map_smul, map_sub, map_one]
    change negativeProjection (f (S j)) ≠ 0
    rw [← eq, ← map_zero f]
    exact fun h => hs.negative j (f.injective h)

theorem suffices_on_carrier [Nonempty B] (e : I ≃ B)
    {S : Fin k → Matrix I I ℂ} (hs : Sharp S) (hc : ScalarJointCommutant S) : k ∈ sizes B := by
  let f := Matrix.reindexAlgEquiv ℂ ℂ e
  have ht := reindex_sharp e hs
  refine ⟨fun j => f (S j), ht, (recovery_iff ht).mpr ?_⟩
  intro G hG
  have commute (j) : f.symm G * S j = S j * f.symm G := by
    apply f.injective
    rw [map_mul, map_mul, f.apply_symm_apply]
    exact hG j
  obtain ⟨c, hc⟩ := hc _ commute
  refine ⟨c, ?_⟩
  apply f.symm.injective
  rw [hc, map_smul, map_one]

theorem three_suffice (hd : 3 ≤ Fintype.card I) : 3 ∈ sizes I := by
  let n := Fintype.card I
  letI : NeZero n := ⟨by unfold n; omega⟩
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let e : ZMod n ≃ I := Fintype.equivOfCardEq (ZMod.card n)
  exact suffices_on_carrier e (S := tests n)
    ⟨tests_hermitian, tests_involution, fun j => (tests_nonzero hd j).1,
      fun j => (tests_nonzero hd j).2⟩ tests_scalar_joint_commutant

theorem two_suffice (hd : Fintype.card I = 2) : 2 ∈ sizes I := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let e : Fin 2 ≃ I := Fintype.equivOfCardEq (by simp [hd])
  let S (j : Fin 2) := qubitTests (j == 1)
  have h : Sharp S := ⟨fun _ => qubitTests_hermitian _, fun _ => qubitTests_involution _,
    fun _ => qubitTests_positive_nonzero _, fun _ => qubitTests_negative_nonzero _⟩
  apply suffices_on_carrier e h
  intro G hG
  apply qubitTests_scalar_joint_commutant G
  intro b
  cases b
  · exact hG 0
  · exact hG 1

/-- Any two sharp decisions lose track of at least one common off-diagonal
block in dimension three or higher. Empty slots are padded by identities. -/
theorem pair_counterexample (hd : 3 ≤ Fintype.card I) (hk : k ≤ 2)
    {S : Fin k → Matrix I I ℂ} (hs : Sharp S) :
    ∃ K : Bool → Matrix I I ℂ, KrausTracePreserving K ∧ PerfectSharpDecisions K S ∧
      ¬ FullRecoveryTarget K := by
  let A (i : ℕ) : Matrix I I ℂ := if h : i < k then S ⟨i, h⟩ else 1
  have hA (i : ℕ) : (A i).IsHermitian := by
    unfold A
    split
    · exact hs.hermitian _
    · exact Matrix.isHermitian_one
  have hAA (i : ℕ) : A i * A i = 1 := by
    unfold A
    split
    · exact hs.involution _
    · exact one_mul _
  obtain ⟨P, hP, hp, hz, ho, h₀, h₁⟩ :=
    common_projection hd (hA 0) (hA 1) (hAA 0) (hAA 1)
  have comm (j : Fin k) : P * S j = S j * P := by
    have hc : P * A j.val = A j.val * P := by
      rcases show j.val = 0 ∨ j.val = 1 by omega with h | h
      · rw [h]
        exact h₀
      · rw [h]
        exact h₁
    simpa only [A, dif_pos j.isLt, Fin.eta] using hc
  exact ⟨dephase P, dephase_preserving hP hp,
    dephase_perfect hP hp S hs.hermitian hs.involution hs.positive comm,
    dephase_irreversible hP hp hz ho⟩

theorem two_necessary (hd : 2 ≤ Fintype.card I) (h : k ∈ sizes I) : 2 ≤ k := by
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨S, hs, hf⟩ := h
  by_contra! hk
  by_cases h₀ : k = 0
  · have hc := (recovery_iff hs).mp hf
    obtain ⟨c, he⟩ := hc (Matrix.of fun _ _ => 1) (by intro j; have hj := j.isLt; omega)
    have hd' : ¬ Fintype.card I ≤ 1 := by omega
    rw [Fintype.card_le_one_iff] at hd'
    push Not at hd'
    obtain ⟨a, b, hne⟩ := hd'
    have hab := congrArg (fun M : Matrix I I ℂ => M a b) he
    simp [hne] at hab
  · let j : Fin k := ⟨0, by omega⟩
    let P := positiveProjection (S j)
    have hP := positiveProjection_hermitian (hs.hermitian j)
    have hp := positiveProjection_idempotent (hs.involution j)
    have ho : P ≠ 1 := by
      intro h
      have ha : P + negativeProjection (S j) = 1 := projections_add _
      rw [h] at ha
      exact hs.negative j (add_left_cancel (ha.trans (add_zero _).symm))
    have comm (i : Fin k) : P * S i = S i * P := by
      rw [show i = j from Fin.ext (by omega)]
      simp only [P, positiveProjection, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
        one_mul, mul_one]
    exact dephase_irreversible hP hp (hs.positive j) ho
      (hf (dephase P) (dephase_preserving hP hp)
        (dephase_perfect hP hp S hs.hermitian hs.involution hs.positive comm))

theorem qubit_minimum (hd : Fintype.card I = 2) : IsLeast (sizes I) 2 :=
  ⟨two_suffice hd, fun _ hk => two_necessary hd.ge hk⟩

theorem higher_minimum (hd : 3 ≤ Fintype.card I) : IsLeast (sizes I) 3 := by
  refine ⟨three_suffice hd, ?_⟩
  rintro k ⟨S, hs, hf⟩
  by_contra! hk
  obtain ⟨K, ht, hd', hno⟩ := pair_counterexample hd (by omega : k ≤ 2) hs
  exact hno (hf K ht hd')

theorem exact_minimum (hd : 2 ≤ Fintype.card I) :
    IsLeast (sizes I) (if Fintype.card I = 2 then 2 else 3) := by
  split
  · exact qubit_minimum ‹_›
  · exact higher_minimum (by omega)

end
end RecognitionPhysics.Derivation.Quantum.SharpMinimum
