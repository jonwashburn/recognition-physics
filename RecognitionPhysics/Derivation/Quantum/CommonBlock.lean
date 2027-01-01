import RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples

open RecognitionPhysics.Consciousness
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open scoped BigOperators Matrix

namespace RecognitionPhysics.Derivation.Quantum.CommonBlock

open Module Matrix Submodule

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem multiply (A B : Matrix I I ℂ) (x : EuclideanSpace ℂ I) :
    toEuclideanLin (A * B) x = toEuclideanLin A (toEuclideanLin B x) := by
  simp [toEuclideanLin_apply, mulVec_mulVec]

theorem unit_apply (x : EuclideanSpace ℂ I) : toEuclideanLin (1 : Matrix I I ℂ) x = x := by
  simp [toEuclideanLin_apply]

/-- An eigenvector of the product and its image under the first involution
span a common invariant subspace of dimension one or two. Neither involution
has to be Hermitian for this part. -/
theorem common_plane {S T : Matrix I I ℂ} (hd : 3 ≤ Fintype.card I)
    (hS : S * S = 1) (hT : T * T = 1) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ I), W ≠ ⊥ ∧ W ≠ ⊤ ∧ finrank ℂ W ≤ 2 ∧
      (∀ x ∈ W, toEuclideanLin S x ∈ W) ∧ (∀ x ∈ W, toEuclideanLin T x ∈ W) := by
  classical
  letI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let s := toEuclideanLin S
  let t := toEuclideanLin T
  have ss (x) : s (s x) = x := by unfold s; rw [← multiply, hS, unit_apply]
  have tt (x) : t (t x) = x := by unfold t; rw [← multiply, hT, unit_apply]
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (s.comp t)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  have hn : v ≠ 0 := hv.2
  have e : s (t v) = c • v := hv.apply_eq_smul
  have ev : t v = c • s v := by rw [← ss (t v), e, map_smul]
  have ew : v = c • t (s v) := by rw [← map_smul, ← ev, tt]
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, zero_smul] at ew
    exact hn ew
  have ew' : t (s v) = c⁻¹ • v := by
    exact (inv_smul_smul₀ hc0 _).symm.trans (congrArg (c⁻¹ • ·) ew.symm)
  let W := Submodule.span ℂ ({v, s v} : Set (EuclideanSpace ℂ I))
  have hvW : v ∈ W := Submodule.subset_span (by simp)
  have hwW : s v ∈ W := Submodule.subset_span (by simp)
  have hdim : finrank ℂ W ≤ 2 := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  refine ⟨W, ?_, ?_, hdim, ?_, ?_⟩
  · intro h
    rw [h] at hvW
    exact hn (by simpa using hvW)
  · intro h
    rw [h, finrank_top, finrank_euclideanSpace] at hdim
    omega
  · intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    change s _ ∈ W
    rw [map_add, map_smul, map_smul, ss]
    exact W.add_mem (W.smul_mem _ hwW) (W.smul_mem _ hvW)
  · intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    change t _ ∈ W
    rw [map_add, map_smul, map_smul, ev, ew']
    exact W.add_mem (W.smul_mem _ (W.smul_mem _ hwW)) (W.smul_mem _ (W.smul_mem _ hvW))

def block (W : Submodule ℂ (EuclideanSpace ℂ I)) : Matrix I I ℂ :=
  Matrix.toEuclideanLin.symm W.starProjection.toLinearMap

theorem block_action (W : Submodule ℂ (EuclideanSpace ℂ I)) (x : EuclideanSpace ℂ I) :
    toEuclideanLin (block W) x = W.starProjection x := by
  rw [block, LinearEquiv.apply_symm_apply]
  rfl

theorem block_hermitian (W : Submodule ℂ (EuclideanSpace ℂ I)) : (block W).IsHermitian := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_conjTranspose_eq_adjoint, block, LinearEquiv.apply_symm_apply]
  exact W.starProjection_isSymmetric.adjoint_eq

theorem block_idempotent (W : Submodule ℂ (EuclideanSpace ℂ I)) : block W * block W = block W := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [multiply, block_action, block_action]
  exact starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)

theorem block_commutes {W : Submodule ℂ (EuclideanSpace ℂ I)} {S : Matrix I I ℂ}
    (hS : S.IsHermitian) (hi : ∀ x ∈ W, toEuclideanLin S x ∈ W) :
    block W * S = S * block W := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  rw [multiply, multiply, block_action, block_action]
  apply Submodule.eq_starProjection_of_mem_orthogonal (hi _ (W.starProjection_apply_mem x))
  rw [← map_sub, Submodule.mem_orthogonal]
  intro u hu
  rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint, hS.eq]
  exact (W.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal x) _ (hi u hu)

theorem block_proper {W : Submodule ℂ (EuclideanSpace ℂ I)} (h₀ : W ≠ ⊥) (h₁ : W ≠ ⊤) :
    block W ≠ 0 ∧ block W ≠ 1 := by
  constructor
  · intro h
    apply h₀
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : W.starProjection x = x := starProjection_eq_self_iff.mpr hx
    rw [← block_action, h, map_zero, LinearMap.zero_apply] at hx'
    simpa using hx'.symm
  · intro h
    apply h₁
    apply Submodule.eq_top_iff'.mpr
    intro x
    apply starProjection_eq_self_iff.mp
    rw [← block_action, h, unit_apply]

theorem common_projection {S T : Matrix I I ℂ} (hd : 3 ≤ Fintype.card I)
    (hs : S.IsHermitian) (ht : T.IsHermitian) (hS : S * S = 1) (hT : T * T = 1) :
    ∃ P : Matrix I I ℂ, P.IsHermitian ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      P * S = S * P ∧ P * T = T * P := by
  obtain ⟨W, h₀, h₁, _, hws, hwt⟩ := common_plane hd hS hT
  obtain ⟨hz, ho⟩ := block_proper h₀ h₁
  exact ⟨block W, block_hermitian W, block_idempotent W, hz, ho,
    block_commutes hs hws, block_commutes ht hwt⟩

end
end RecognitionPhysics.Derivation.Quantum.CommonBlock
