import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.CubicalChainComplex

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace AllDimensionalCubicalBoundary

open MultiDistinctionGeometry
open CubicalChainComplex

structure HigherFaceCert (n : ℕ) where
  dim : ℕ
  twoFaceLedger : List (TwoFaceCert n)

def HigherFaceCert.secondBoundary {n : ℕ} (F : HigherFaceCert n) : Config n → ℤ :=
  fun w => F.twoFaceLedger.foldl (fun acc Q => acc + Q.boundaryBoundary w) 0

theorem higherFace_secondBoundary_zero {n : ℕ} (F : HigherFaceCert n) :
    F.secondBoundary = fun _ => 0 :=
  twoFaceCert_list_boundary_squared_zero F.twoFaceLedger

abbrev HigherChain (n : ℕ) := List (HigherFaceCert n)

def HigherChain.secondBoundary {n : ℕ} (C : HigherChain n) : Config n → ℤ :=
  fun w => C.foldl (fun acc F => acc + F.secondBoundary w) 0

theorem higherChain_secondBoundary_zero {n : ℕ} (C : HigherChain n) :
    HigherChain.secondBoundary C = fun _ => 0 := by
  induction C with
  | nil =>
      funext w
      simp [HigherChain.secondBoundary]
  | cons F rest ih =>
      funext w
      have hF := congrFun (higherFace_secondBoundary_zero F) w
      have hrest := congrFun ih w
      simp [HigherChain.secondBoundary] at hrest
      simp [HigherChain.secondBoundary, List.foldl_cons, hF, hrest]

structure AllDimensionalBoundaryAPI where
  secondBoundary :
    ∀ {n : ℕ}, HigherChain n → Config n → ℤ
  square_zero :
    ∀ {n : ℕ} (C : HigherChain n), secondBoundary C = fun _ => 0

def deltaCubicalBoundaryAPI : AllDimensionalBoundaryAPI where
  secondBoundary := fun C => HigherChain.secondBoundary C
  square_zero := fun C => higherChain_secondBoundary_zero C

theorem all_dimensional_cubical_boundary_headline :
    (∀ {n : ℕ} (F : HigherFaceCert n), F.secondBoundary = fun _ => 0)
      ∧ (∀ {n : ℕ} (C : HigherChain n), HigherChain.secondBoundary C = fun _ => 0)
      ∧ (∀ {n : ℕ} (C : HigherChain n),
          deltaCubicalBoundaryAPI.secondBoundary C = fun _ => 0) :=
  ⟨higherFace_secondBoundary_zero, higherChain_secondBoundary_zero,
    fun C => deltaCubicalBoundaryAPI.square_zero C⟩

end AllDimensionalCubicalBoundary
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
