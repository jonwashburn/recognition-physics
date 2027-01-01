/-
Copyright (c) 2026 Sirui Lu and TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described at
https://www.apache.org/licenses/LICENSE-2.0 .
Authors: Sirui Lu, TNLean contributors

Compact-base trace separation follows the argument of
QICLean/Channel/EntanglementWitness.lean and PPTIndecomposable.lean,
commit 5c85eeab2137dd9ec072494fe760dc2c769f2b9d. The generators below are
the canonical finite product-vector cone and actual local density bases.
-/
/- Modified for Recognition Physics. The namespace, imports, documentation
and audit commands have been adapted for this library. -/
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.SeparableCompact
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.DecomposableSeparation
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ChoiBlockPositive

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius
variable {A B : Type*} [Fintype A] [Fintype B]

theorem blockPositive_of_nonneg_normalizedSeparable [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] {W : Bipartite A B} (hW : W.IsHermitian)
    (hn : ∀ X, NormalizedSeparable X → 0 ≤ (X*W).trace.re) : BlockPositive W := by
  let a₀ : A := Classical.choice inferInstance
  let b₀ : B := Classical.choice inferInstance
  refine ⟨hW,fun u v => ?_⟩
  let D := normalizeDensity a₀ (pure u) ⊗ₖ normalizeDensity b₀ (pure v)
  have hD : D ∈ ProductDensitySet :=
    ⟨_,_,⟨normalizeDensity_positive a₀ (pure_positive u),
      normalizeDensity_trace a₀ (pure_positive u)⟩,
      ⟨normalizeDensity_positive b₀ (pure_positive v),
      normalizeDensity_trace b₀ (pure_positive v)⟩,rfl⟩
  have hp := hn D ⟨productDensitySet_separable hD,productDensitySet_trace hD⟩
  have hw := mul_nonneg (Complex.nonneg_iff.mp (pure_positive u).trace_nonneg).1
    (Complex.nonneg_iff.mp (pure_positive v).trace_nonneg).1
  have hq : 0 ≤ (pure (productVector u v) * W).trace.re := by
    rw [pure_product_normalize a₀ b₀ u v, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_nonneg hw hp
  rw [trace_pure_mul] at hq
  exact Complex.nonneg_iff.mpr
    ⟨hq,(hW.im_star_dotProduct_mulVec_self (productVector u v)).symm⟩

theorem exists_blockPositive_negative_separator [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] {R : Bipartite A B}
    (hR : R.IsHermitian) (hRT : R.trace = 1) (hnot : ¬Separable R) :
    ∃ W : Bipartite A B, BlockPositive W ∧ (W*R).trace.re < 0 := by
  classical
  letI : LocallyConvexSpace ℝ (Bipartite A B) := NormedSpace.toLocallyConvexSpace
  let K : Set (Bipartite A B) := {X | NormalizedSeparable X}
  have hwK : R ∉ K := fun h => hnot h.1
  obtain ⟨f,u,v,hfR,huv,hfK⟩ :=
    geometric_hahn_banach_closed_compact (convex_singleton R) isClosed_singleton
      convex_normalizedSeparable compact_normalizedSeparable
      (by rw [Set.disjoint_singleton_left]; exact hwK)
  let c : ℝ := (u+v)/2
  have hfc : f R < c := by
    have h := hfR R rfl
    dsimp only [c]
    linarith
  have hcK : ∀ X ∈ K, c < f X := by
    intro X hX
    have h := hfK X hX
    dsimp only [c]
    linarith
  obtain ⟨H,hH,hrep⟩ := exists_isHermitian_trace_form_re f.toLinearMap
  have hf : ∀ X : Bipartite A B, X.IsHermitian → f X = (X*H).trace.re := by
    intro X hX
    exact hrep X hX
  let W : Bipartite A B := H-(c:ℂ) • 1
  have hW : W.IsHermitian := by
    refine hH.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hpair : ∀ X : Bipartite A B, X.IsHermitian → X.trace = 1 →
      (X*W).trace.re = f X-c := by
    intro X hX hXT
    rw [show W = H-(c:ℂ) • 1 from rfl, mul_sub, Matrix.trace_sub,
      Complex.sub_re, mul_smul_comm, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul, hXT, Complex.one_re, mul_one, ←hf X hX]
  have hn : ∀ X, NormalizedSeparable X → 0 ≤ (X*W).trace.re := by
    intro X hX
    rw [hpair X (separable_positive hX.1).isHermitian hX.2]
    exact sub_nonneg.mpr (hcK X hX).le
  refine ⟨W,blockPositive_of_nonneg_normalizedSeparable hW hn,?_⟩
  rw [Matrix.trace_mul_comm, hpair R hR hRT]
  linarith

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
