import RecognitionPhysics.Derivation.Quantum.RegisterOperators

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePostingAtomicNormalization

open Matrix
open RecognitionPhysics.Derivation.Quantum.RegisterOperators

def atomicCrossing (axis : Fin 3) : RM 4 := crossing axis.castSucc 3

theorem atomicCrossing_unitary (axis : Fin 3) :
    (atomicCrossing axis)ᴴ * atomicCrossing axis = 1 := by
  exact crossing_unitary_all axis.castSucc 3

theorem atomicCrossing_hermitian (axis : Fin 3) :
    (atomicCrossing axis)ᴴ = atomicCrossing axis := by
  have h : axis.castSucc ≠ (3 : Fin 4) := by fin_cases axis <;> decide
  exact crossing_conjTranspose h

def atomicHopEntry {F : Type*} [AddCommGroup F] [Module ℂ F]
    (axis : Fin 3) (theta : ℝ) (W : F →ₗ[ℂ] F)
    (x y : Idx 4) : F →ₗ[ℂ] F :=
  (Complex.exp (Complex.I * theta) * atomicCrossing axis x y) • W

end RecognitionPhysics.Derivation.Foundation.NativePostingAtomicNormalization
