/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described at
https://www.apache.org/licenses/LICENSE-2.0 .
Authors: TNLean contributors

Adapted from QICLean/Channel/DecomposableWitness.lean, commit
5c85eeab2137dd9ec072494fe760dc2c769f2b9d. Generic finite carriers,
canonical input-first Choi convention and the square-factor density base.
-/
/- Modified for Recognition Physics. The namespace, imports, documentation
and audit commands have been adapted for this library. -/
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.ChoiDecomposable
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.DensityCompact
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.DensityNormalization

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Frobenius
variable {A B : Type*} [Fintype A] [Fintype B]

theorem partialTransposeLeft_smul (c : ℂ) (X : Bipartite A B) :
    partialTransposeLeft (c • X) = c • partialTransposeLeft X := rfl

theorem trace_partialTransposeLeft (X : Bipartite A B) :
    (partialTransposeLeft X).trace = X.trace := rfl

theorem continuous_partialTransposeLeft :
    Continuous (partialTransposeLeft : Bipartite A B → Bipartite A B) := by
  refine continuous_matrix fun p q => ?_
  unfold partialTransposeLeft
  fun_prop

theorem trace_partialTransposeLeft_mul (X Y : Bipartite A B) :
    (partialTransposeLeft X * Y).trace =
      (X * partialTransposeLeft Y).trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, partialTransposeLeft,
    Fintype.sum_prod_type]
  calc
    ∑ i₁, ∑ k, ∑ i₂, ∑ l,
        X (i₂,k) (i₁,l) * Y (i₂,l) (i₁,k) =
      ∑ i₁, ∑ i₂, ∑ k, ∑ l,
        X (i₂,k) (i₁,l) * Y (i₂,l) (i₁,k) := by
          apply Finset.sum_congr rfl
          intro i₁ _
          rw [Finset.sum_comm]
    _ = ∑ i₂, ∑ i₁, ∑ k, ∑ l,
        X (i₂,k) (i₁,l) * Y (i₂,l) (i₁,k) := by rw [Finset.sum_comm]
    _ = ∑ i₂, ∑ k, ∑ i₁, ∑ l,
        X (i₂,k) (i₁,l) * Y (i₂,l) (i₁,k) := by
          apply Finset.sum_congr rfl
          intro i₂ _
          rw [Finset.sum_comm]
    _ = _ := rfl

theorem convex_decomposableChoi :
    Convex ℝ {W : Bipartite A B | DecomposableChoi W} := by
  rintro X ⟨PX,QX,hPX,hQX,rfl⟩ Y ⟨PY,QY,hPY,hQY,rfl⟩ a b ha hb _
  refine ⟨a • PX + b • PY, a • QX + b • QY,
    (hPX.smul ha).add (hPY.smul hb), (hQX.smul ha).add (hQY.smul hb), ?_⟩
  ext p q
  simp [partialTransposeLeft, Matrix.add_apply, Matrix.smul_apply]
  ring

def NormalizedDecomposable (W : Bipartite A B) : Prop :=
  ∃ a : ℝ, ∃ P Q : Bipartite A B,
    a ∈ Set.Icc 0 1 ∧ Density P ∧ Density Q ∧
      W = (a : ℂ) • P + ((1-a : ℝ) : ℂ) • partialTransposeLeft Q

theorem compact_normalizedDecomposable [DecidableEq A] [DecidableEq B] :
    IsCompact {W : Bipartite A B | NormalizedDecomposable W} := by
  let D : Set (Bipartite A B) := {P | Density P}
  let K := (Set.Icc (0 : ℝ) 1 ×ˢ D) ×ˢ D
  let f : ((ℝ × Bipartite A B) × Bipartite A B) → Bipartite A B :=
    fun z => (z.1.1 : ℂ) • z.1.2 +
      ((1-z.1.1 : ℝ) : ℂ) • partialTransposeLeft z.2
  have hD : IsCompact D := compact_density
  have hK : IsCompact K := (isCompact_Icc.prod hD).prod hD
  have hf : Continuous f := by
    dsimp only [f]
    apply Continuous.add
    · fun_prop
    · exact (by fun_prop : Continuous (fun z : ((ℝ × Bipartite A B) ×
          Bipartite A B) => ((1-z.1.1 : ℝ) : ℂ))).smul
        (continuous_partialTransposeLeft.comp continuous_snd)
  have he : {W : Bipartite A B | NormalizedDecomposable W} = f '' K := by
    ext W
    constructor
    · rintro ⟨a,P,Q,ha,hP,hQ,rfl⟩
      exact ⟨((a,P),Q), ⟨⟨ha,hP⟩,hQ⟩, rfl⟩
    · rintro ⟨⟨⟨a,P⟩,Q⟩,⟨⟨ha,hP⟩,hQ⟩,rfl⟩
      exact ⟨a,P,Q,ha,hP,hQ,rfl⟩
  rw [he]
  exact hK.image hf

theorem normalizedDecomposable_iff [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (W : Bipartite A B) :
    NormalizedDecomposable W ↔ DecomposableChoi W ∧ W.trace = 1 := by
  constructor
  · rintro ⟨a,P,Q,ha,hP,hQ,rfl⟩
    refine ⟨⟨(a:ℂ) • P, ((1-a:ℝ):ℂ) • Q,
      hP.1.smul (by exact_mod_cast ha.1),
      hQ.1.smul (by exact_mod_cast sub_nonneg.mpr ha.2), ?_⟩, ?_⟩
    · rw [partialTransposeLeft_smul]
    · rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
        trace_partialTransposeLeft, hP.2, hQ.2]
      simp only [smul_eq_mul]
      push_cast
      ring
  · rintro ⟨⟨P,Q,hP,hQ,hW⟩,htr⟩
    let x₀ : A × B := Classical.choice inferInstance
    have hsum : P.trace.re + Q.trace.re = 1 := by
      have h := congrArg Complex.re htr
      rw [hW, Matrix.trace_add, trace_partialTransposeLeft] at h
      simpa using h
    refine ⟨P.trace.re, normalizeDensity x₀ P, normalizeDensity x₀ Q, ?_,
      ⟨normalizeDensity_positive x₀ hP, normalizeDensity_trace x₀ hP⟩,
      ⟨normalizeDensity_positive x₀ hQ, normalizeDensity_trace x₀ hQ⟩, ?_⟩
    · refine ⟨(Complex.nonneg_iff.mp hP.trace_nonneg).1, ?_⟩
      have := (Complex.nonneg_iff.mp hQ.trace_nonneg).1
      linarith
    · calc
        W = P + partialTransposeLeft Q := hW
        _ = (P.trace.re : ℂ) • normalizeDensity x₀ P +
            partialTransposeLeft ((Q.trace.re : ℂ) • normalizeDensity x₀ Q) := by
              rw [trace_smul_normalizeDensity x₀ hP,
                trace_smul_normalizeDensity x₀ hQ]
        _ = _ := by
          rw [partialTransposeLeft_smul,
            show Q.trace.re = 1-P.trace.re by linarith]

theorem convex_normalizedDecomposable [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] :
    Convex ℝ {W : Bipartite A B | NormalizedDecomposable W} := by
  intro X hX Y hY a b ha hb hab
  obtain ⟨hXD,hXT⟩ := (normalizedDecomposable_iff X).mp hX
  obtain ⟨hYD,hYT⟩ := (normalizedDecomposable_iff Y).mp hY
  apply (normalizedDecomposable_iff _).mpr
  refine ⟨convex_decomposableChoi hXD hYD ha hb hab, ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hXT, hYT]
  change (a:ℂ)*1+(b:ℂ)*1=1
  rw [mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
