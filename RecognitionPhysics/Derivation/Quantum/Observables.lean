import RecognitionPhysics.Derivation.Quantum.HilbertSpace
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace RecognitionPhysics.Derivation.Quantum

open scoped InnerProductSpace

structure Observable (H : Type*) [RSHilbertSpace H] where

  op : H →L[ℂ] H

  self_adjoint : ∀ x y : H, ⟪op x, y⟫_ℂ = ⟪x, op y⟫_ℂ

structure Projector (H : Type*) [RSHilbertSpace H] extends Observable H where

  idempotent : op.comp op = op

structure Hamiltonian (H : Type*) [RSHilbertSpace H] extends Observable H where

  bounded_below : ∃ E₀ : ℝ, ∀ ψ : NormalizedState H,
    (⟪op ψ.vec, ψ.vec⟫_ℂ).re ≥ E₀

end RecognitionPhysics.Derivation.Quantum
