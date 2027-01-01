/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described at
https://www.apache.org/licenses/LICENSE-2.0 .
Authors: TNLean contributors

Compact-base Hahn--Banach argument adapted from QICLean/Channel/
PPTIndecomposable.lean, commit 5c85eeab2137dd9ec072494fe760dc2c769f2b9d.
Endpoint positivity below uses canonical normalized pure quadratic tests.
-/
/- Modified for Recognition Physics. The namespace, imports, documentation
and audit commands have been adapted for this library. -/
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.DecomposableCompact
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.TraceDuality
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ConjugateGram
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {A B : Type*} [Fintype A] [Fintype B]

theorem hermitian_partialTransposeLeft {R : Bipartite A B} (hR : R.IsHermitian) :
    (partialTransposeLeft R).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro p q
  exact hR.apply (q.1,p.2) (p.1,q.2)

theorem NormalizedDecomposable.isHermitian [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] {W : Bipartite A B}
    (hW : NormalizedDecomposable W) : W.IsHermitian := by
  obtain ⟨⟨P,Q,hP,hQ,rfl⟩,_⟩ := (normalizedDecomposable_iff W).mp hW
  exact hP.isHermitian.add (hermitian_partialTransposeLeft hQ.isHermitian)

theorem positive_of_nonneg_density {N : Type*} [Fintype N] [DecidableEq N]
    (n₀ : N) {R : Operator N} (hR : R.IsHermitian)
    (hn : ∀ X, Density X → 0 ≤ (X * R).trace.re) : R.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hR
  intro v
  let D := normalizeDensity n₀ (pure v)
  have hD : Density D :=
    ⟨normalizeDensity_positive n₀ (pure_positive v),
      normalizeDensity_trace n₀ (pure_positive v)⟩
  have hq : 0 ≤ (pure v * R).trace.re := by
    have hs := mul_nonneg
      (Complex.nonneg_iff.mp (pure_positive v).trace_nonneg).1 (hn D hD)
    have he : (pure v * R).trace.re = (pure v).trace.re * (D * R).trace.re := by
      conv_lhs => rw [← trace_smul_normalizeDensity n₀ (pure_positive v)]
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rw [he]
    exact hs
  rw [trace_pure_mul] at hq
  exact Complex.nonneg_iff.mpr
    ⟨hq, (hR.im_star_dotProduct_mulVec_self v).symm⟩

theorem PPT_of_nonneg_normalizedDecomposable [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] {R : Bipartite A B} (hR : R.IsHermitian)
    (hn : ∀ X, NormalizedDecomposable X → 0 ≤ (X * R).trace.re) : PPT R := by
  let x₀ : A × B := Classical.choice inferInstance
  have hp : R.PosSemidef := by
    apply positive_of_nonneg_density x₀ hR
    intro D hD
    apply hn D
    exact ⟨1,D,D,by simp,hD,hD,by simp⟩
  have ht : (partialTransposeLeft R).PosSemidef := by
    apply positive_of_nonneg_density x₀ (hermitian_partialTransposeLeft hR)
    intro D hD
    have hd : NormalizedDecomposable (partialTransposeLeft D) :=
      ⟨0,D,D,by simp,hD,hD,by simp⟩
    have h := hn _ hd
    rw [trace_partialTransposeLeft_mul] at h
    exact h
  exact ⟨hp, by simpa [partialTransposeLeft_eq] using ht.transpose⟩

theorem exists_PPT_negative_separator [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] {W : Bipartite A B}
    (hW : W.IsHermitian) (htr : W.trace = 1) (hnot : ¬ DecomposableChoi W) :
    ∃ R : Bipartite A B, PPT R ∧ (W * R).trace.re < 0 := by
  classical
  letI : LocallyConvexSpace ℝ (Bipartite A B) := NormedSpace.toLocallyConvexSpace
  let K : Set (Bipartite A B) := {X | NormalizedDecomposable X}
  have hKconvex : Convex ℝ K := convex_normalizedDecomposable
  have hKcompact : IsCompact K := compact_normalizedDecomposable
  have hwK : W ∉ K := fun hw => hnot ((normalizedDecomposable_iff W).mp hw).1
  obtain ⟨f,u,v,hfW,huv,hfK⟩ :=
    geometric_hahn_banach_closed_compact (convex_singleton W) isClosed_singleton
      hKconvex hKcompact (by rw [Set.disjoint_singleton_left]; exact hwK)
  let c : ℝ := (u+v)/2
  have hfc : f W < c := by
    have h := hfW W rfl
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
  let R : Bipartite A B := H - (c:ℂ) • 1
  have hR : R.IsHermitian := by
    refine hH.sub ?_
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Complex.star_def, Complex.conj_ofReal]
  have hpair : ∀ X : Bipartite A B, X.IsHermitian → X.trace = 1 →
      (X*R).trace.re = f X - c := by
    intro X hX hXT
    rw [show R = H-(c:ℂ) • 1 from rfl, mul_sub, Matrix.trace_sub,
      Complex.sub_re, mul_smul_comm, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul, hXT, Complex.one_re, mul_one,
      ← hf X hX]
  have hn : ∀ X, NormalizedDecomposable X → 0 ≤ (X*R).trace.re := by
    intro X hX
    rw [hpair X hX.isHermitian ((normalizedDecomposable_iff X).mp hX).2]
    exact sub_nonneg.mpr (hcK X hX).le
  refine ⟨R,PPT_of_nonneg_normalizedDecomposable hR hn,?_⟩
  rw [hpair W hW htr]
  linarith

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
