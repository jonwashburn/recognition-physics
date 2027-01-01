import Mathlib
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.MultiDistinctionGeometry

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace CubicalChainComplex

structure BoundaryPair (C₂ C₁ C₀ : Type*) [Zero C₀] where
  d₂ : C₂ → C₁
  d₁ : C₁ → C₀
  square_zero : ∀ c : C₂, d₁ (d₂ c) = 0

def squareBoundaryPair : BoundaryPair ℤ MultiDistinctionGeometry.C1 MultiDistinctionGeometry.C0 where
  d₂ := MultiDistinctionGeometry.d2
  d₁ := MultiDistinctionGeometry.d1
  square_zero := by
    intro c
    exact MultiDistinctionGeometry.boundary_squared_zero c

theorem ambient_two_face_square_zero {n : ℕ}
    (base : MultiDistinctionGeometry.Config n) (i j : Fin n) (c : ℤ) :
    MultiDistinctionGeometry.faceBoundaryBoundary base i j c = fun _ => 0 :=
  MultiDistinctionGeometry.face_boundary_squared_zero_general base i j c

theorem cubical_chain_complex_headline :
    (∀ c : ℤ, squareBoundaryPair.d₁ (squareBoundaryPair.d₂ c) = 0)
      ∧ (∀ (n : ℕ) (base : MultiDistinctionGeometry.Config n) (i j : Fin n) (c : ℤ),
          MultiDistinctionGeometry.faceBoundaryBoundary base i j c = fun _ => 0) :=
  ⟨squareBoundaryPair.square_zero, fun _ base i j c => ambient_two_face_square_zero base i j c⟩

structure TwoFaceCert (n : ℕ) where
  base : MultiDistinctionGeometry.Config n
  i : Fin n
  j : Fin n
  coeff : ℤ

def TwoFaceCert.boundaryBoundary {n : ℕ} (F : TwoFaceCert n) :
    MultiDistinctionGeometry.Config n → ℤ :=
  MultiDistinctionGeometry.faceBoundaryBoundary F.base F.i F.j F.coeff

theorem twoFaceCert_boundary_squared_zero {n : ℕ} (F : TwoFaceCert n) :
    F.boundaryBoundary = fun _ => 0 :=
  ambient_two_face_square_zero F.base F.i F.j F.coeff

theorem twoFaceCert_list_boundary_squared_zero {n : ℕ} (faces : List (TwoFaceCert n)) :
    (fun w : MultiDistinctionGeometry.Config n =>
      faces.foldl (fun acc F => acc + F.boundaryBoundary w) 0) = fun _ => 0 := by
  induction faces with
  | nil =>
      funext w
      simp
  | cons F rest ih =>
      funext w
      have hF := congrFun (twoFaceCert_boundary_squared_zero F) w
      have hrest := congrFun ih w
      simp [List.foldl_cons, hF, hrest]

theorem finite_two_face_ledger_square_zero :
    ∀ (n : ℕ) (faces : List (TwoFaceCert n)),
      (fun w : MultiDistinctionGeometry.Config n =>
        faces.foldl (fun acc F => acc + F.boundaryBoundary w) 0) = fun _ => 0 :=
  fun n faces => twoFaceCert_list_boundary_squared_zero (n := n) faces

end CubicalChainComplex
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
