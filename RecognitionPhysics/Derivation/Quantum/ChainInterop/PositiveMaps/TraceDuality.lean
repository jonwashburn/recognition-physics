/-
Copyright (c) 2026 Sirui Lu and TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described at
https://www.apache.org/licenses/LICENSE-2.0 .
Authors: Sirui Lu

Trace-form representation adapted from QICLean/Channel/EntanglementWitness.lean,
commit 5c85eeab2137dd9ec072494fe760dc2c769f2b9d. Namespace, imports and
packaging adapted for the canonical finite positive-map library.
-/
/- Modified for Recognition Physics. The namespace, imports, documentation
and audit commands have been adapted for this library. -/
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
variable {A : Type*} [Fintype A]

def traceFormReal : Operator A →ₗ[ℝ] Operator A →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X H => (X * H).trace.re)
    (fun X Y H => by dsimp; rw [add_mul, trace_add, Complex.add_re])
    (fun c X H => by
      dsimp
      rw [smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul])
    (fun X H K => by dsimp; rw [mul_add, trace_add, Complex.add_re])
    (fun c X H => by
      dsimp
      rw [mul_smul_comm, trace_smul, Complex.smul_re, smul_eq_mul])

theorem traceFormReal_self_conjTranspose_eq_zero_iff (H : Operator A) :
    traceFormReal H Hᴴ = 0 ↔ H = 0 := by
  constructor
  · intro h
    have hn := (Matrix.posSemidef_self_mul_conjTranspose H).trace_nonneg
    have ht : (H * Hᴴ).trace = 0 :=
      Complex.ext h (RCLike.nonneg_iff (K := ℂ).mp hn).2
    exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp ht
  · rintro rfl
    simp [traceFormReal]

def traceFormRep : Operator A →ₗ[ℝ] (Operator A →ₗ[ℝ] ℝ) :=
  (traceFormReal (A := A)).flip

theorem traceFormRep_injective : Function.Injective (traceFormRep (A := A)) := by
  rw [injective_iff_map_eq_zero]
  intro H hH
  have hv : traceFormReal Hᴴ H = 0 := by
    change traceFormRep H Hᴴ = 0
    rw [hH]
    rfl
  have hz : traceFormReal H Hᴴ = 0 := by
    change (H * Hᴴ).trace.re = 0
    change (Hᴴ * H).trace.re = 0 at hv
    rw [Matrix.trace_mul_comm]
    exact hv
  exact (traceFormReal_self_conjTranspose_eq_zero_iff H).mp hz

theorem exists_trace_form_re (g : Operator A →ₗ[ℝ] ℝ) :
    ∃ H : Operator A, ∀ X, g X = (X * H).trace.re := by
  have hd : Module.finrank ℝ (Operator A) =
      Module.finrank ℝ (Operator A →ₗ[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := Operator A)).symm
  have hs : Function.Surjective (traceFormRep (A := A)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp
      traceFormRep_injective
  obtain ⟨H,hH⟩ := hs g
  exact ⟨H,fun X => by rw [← hH]; rfl⟩

theorem exists_isHermitian_trace_form_re (g : Operator A →ₗ[ℝ] ℝ) :
    ∃ H : Operator A, H.IsHermitian ∧
      ∀ X : Operator A, X.IsHermitian → g X = (X * H).trace.re := by
  obtain ⟨H,hH⟩ := exists_trace_form_re g
  refine ⟨((2⁻¹ : ℝ) : ℂ) • (H + Hᴴ), ?_, ?_⟩
  · change (((2⁻¹ : ℝ) : ℂ) • (H + Hᴴ))ᴴ = _
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
    rw [add_comm]
  · intro X hX
    rw [hH X]
    have hc : (X * Hᴴ).trace = star ((X * H).trace) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX,
        Matrix.trace_mul_comm]
    have hr : (X * Hᴴ).trace.re = (X * H).trace.re := by
      rw [hc, Complex.star_def, Complex.conj_re]
    rw [mul_smul_comm, Matrix.trace_smul, Matrix.mul_add,
      Matrix.trace_add, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, hr]
    ring

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
