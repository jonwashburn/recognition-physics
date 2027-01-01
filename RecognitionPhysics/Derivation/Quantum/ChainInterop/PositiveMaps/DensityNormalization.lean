/-
Copyright (c) 2026 TNLean contributors. All rights reserved.
Released under Apache 2.0 license as described at
https://www.apache.org/licenses/LICENSE-2.0 .
Authors: TNLean contributors

Adapted from QICLean/Algebra/PositiveSemidefiniteNormalization.lean,
commit 5c85eeab2137dd9ec072494fe760dc2c769f2b9d.
-/
/- Modified for Recognition Physics. The namespace, imports, documentation
and audit commands have been adapted for this library. -/
import RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
variable {A : Type*} [Fintype A]

def normalizeDensity (_a₀ : A) (M : Operator A) : Operator A := by
  classical
  exact if M.trace.re = 0 then
      ((Fintype.card A : ℂ)⁻¹) • (1 : Operator A)
    else (((M.trace.re)⁻¹ : ℝ) : ℂ) • M

theorem positive_trace_real {M : Operator A} (hM : M.PosSemidef) :
    M.trace = (M.trace.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using (Complex.nonneg_iff.mp hM.trace_nonneg).2.symm

theorem normalizeDensity_positive (a₀ : A) {M : Operator A} (hM : M.PosSemidef) :
    (normalizeDensity a₀ M).PosSemidef := by
  classical
  let : Nonempty A := ⟨a₀⟩
  rw [normalizeDensity]
  split_ifs
  · apply Matrix.PosSemidef.one.smul (a := ((Fintype.card A : ℂ)⁻¹))
    exact inv_nonneg_of_nonneg (by positivity : (0 : ℂ) ≤ Fintype.card A)
  · apply hM.smul
    exact_mod_cast inv_nonneg.mpr (Complex.nonneg_iff.mp hM.trace_nonneg).1

theorem normalizeDensity_trace (a₀ : A) {M : Operator A} (hM : M.PosSemidef) :
    (normalizeDensity a₀ M).trace = 1 := by
  classical
  let : Nonempty A := ⟨a₀⟩
  rw [normalizeDensity]
  split_ifs with htr
  · rw [Matrix.trace_smul, Matrix.trace_one]
    exact inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  · rw [Matrix.trace_smul, positive_trace_real hM]
    change ((M.trace.re⁻¹ : ℝ) : ℂ) * (M.trace.re : ℂ) = 1
    exact_mod_cast inv_mul_cancel₀ htr

theorem trace_smul_normalizeDensity (a₀ : A) {M : Operator A} (hM : M.PosSemidef) :
    (M.trace.re : ℂ) • normalizeDensity a₀ M = M := by
  classical
  let : Nonempty A := ⟨a₀⟩
  rw [normalizeDensity]
  split_ifs with htr
  · have ht : M.trace = 0 := by
      rw [positive_trace_real hM, htr, Complex.ofReal_zero]
    have hM0 : M = 0 := hM.trace_eq_zero_iff.mp ht
    rw [hM0]
    simp
  · rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ htr]
    simp

end RecognitionPhysics.Derivation.Quantum.ChainInterop.PositiveMaps
