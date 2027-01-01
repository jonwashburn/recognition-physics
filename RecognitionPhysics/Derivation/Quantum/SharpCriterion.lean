import RecognitionPhysics.Derivation.Quantum.CommonBlock
import RecognitionPhysics.Derivation.Quantum.SharpDephasing

open RecognitionPhysics.Consciousness
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open scoped BigOperators Matrix

namespace RecognitionPhysics.Derivation.Quantum.SharpCriterion

open CommonBlock SharpDephasing Matrix

noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I]

/-- Both spectral subspaces occur. Their normalized projections define the
two inputs of a binary discrimination problem. -/
structure Sharp (S : J → Matrix I I ℂ) : Prop where
  hermitian : ∀ j, (S j).IsHermitian
  involution : ∀ j, S j * S j = 1
  positive : ∀ j, positiveProjection (S j) ≠ 0
  negative : ∀ j, negativeProjection (S j) ≠ 0

/-- If a nonscalar matrix commutes with all the decisions, one of its
eigenspaces gives a common block. The matrix need not be normal. -/
theorem common_eigenspace [Nonempty I] {S : J → Matrix I I ℂ}
    (hs : ∀ j, (S j).IsHermitian) (h : ¬ ScalarJointCommutant S) :
    ∃ P : Matrix I I ℂ, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      ∀ j, P * S j = S j * P := by
  unfold ScalarJointCommutant at h
  push Not at h
  obtain ⟨G, hg, hn⟩ := h
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (toEuclideanLin G)
  let W := Module.End.eigenspace (toEuclideanLin G) c
  have h₀ : W ≠ ⊥ := by
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hmem : v ∈ W := Module.End.mem_eigenspace_iff.mpr hv.apply_eq_smul
    intro hw
    rw [hw] at hmem
    exact hv.2 (by simpa using hmem)
  have h₁ : W ≠ ⊤ := by
    intro he
    apply hn c
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro x
    have hx : x ∈ W := he.symm ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hx
    rw [hx, map_smul, LinearMap.smul_apply, unit_apply]
  obtain ⟨hz, ho⟩ := block_proper h₀ h₁
  refine ⟨block W, block_hermitian W, block_idempotent W, hz, ho, ?_⟩
  intro j
  apply block_commutes (hs j)
  intro x hx
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  rw [← multiply, hg j, multiply, hx, map_smul]

/-- Failure of the scalar test has a concrete witness on the input carrier.
It uses just two Kraus operators. -/
theorem sharp_counterexample [Nonempty I] {S : J → Matrix I I ℂ} (hs : Sharp S)
    (h : ¬ ScalarJointCommutant S) :
    ∃ P : Matrix I I ℂ, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      KrausTracePreserving (dephase P) ∧ PerfectSharpDecisions (dephase P) S ∧
      ¬ FullRecoveryTarget (dephase P) := by
  obtain ⟨P, hP, hp, hz, ho, hc⟩ := common_eigenspace hs.hermitian h
  exact ⟨P, hP, hp, hz, ho, dephase_preserving hP hp,
    dephase_perfect hP hp S hs.hermitian hs.involution hs.positive hc,
    dephase_irreversible hP hp hz ho⟩

/-- Testing recovery against every two-block dephasing channel suffices to
certify recovery against arbitrary finite channels. -/
theorem dephasing_criterion [Nonempty I] {S : J → Matrix I I ℂ} (hs : Sharp S) :
    ScalarJointCommutant S ↔ ∀ P : Matrix I I ℂ, P.IsHermitian → P * P = P →
      PerfectSharpDecisions (dephase P) S → FullRecoveryTarget (dephase P) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  constructor
  · intro h P hP hp hdec
    exact ConsequentialDecisionRecovery.sharp_decision_recovery (dephase P) i
      (dephase_preserving hP hp) S hs.hermitian hs.involution hs.positive hs.negative h hdec
  · intro h
    by_contra hn
    obtain ⟨P, hP, hp, _, _, _, hd, hf⟩ := sharp_counterexample hs hn
    exact hf (h P hP hp hd)

section
variable {B : Type} [Fintype B] [DecidableEq B]

def ForcesRecovery (S : J → Matrix B B ℂ) : Prop :=
  ∀ {O A : Type} [Fintype O] [Fintype A] [DecidableEq O] [DecidableEq A]
    (K : A → Matrix O B ℂ), KrausTracePreserving K → PerfectSharpDecisions K S →
      FullRecoveryTarget K

/-- An exact characterization for arbitrary families of sharp binary decisions
on a finite nonempty input carrier. Recovery includes every finite reference. -/
theorem recovery_iff [Nonempty B] {S : J → Matrix B B ℂ} (hs : Sharp S) :
    ForcesRecovery S ↔ ScalarJointCommutant S := by
  constructor
  · intro h
    apply (dephasing_criterion hs).mpr
    intro P hP hp
    exact h (dephase P) (dephase_preserving hP hp)
  · intro h O A fo fa do' da K ht hd
    obtain ⟨i⟩ := ‹Nonempty B›
    exact ConsequentialDecisionRecovery.sharp_decision_recovery K i ht S
      hs.hermitian hs.involution hs.positive hs.negative h hd

end
end
end RecognitionPhysics.Derivation.Quantum.SharpCriterion
