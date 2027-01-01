import Mathlib

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace MultiDistinctionGeometry

abbrev Config (n : ℕ) := Fin n → Bool

def diff {n : ℕ} (i : Fin n) (f : Config n → ℤ) : Config n → ℤ :=
  fun v => f (Function.update v i true) - f (Function.update v i false)

theorem diff_comm {n : ℕ} (i j : Fin n) (f : Config n → ℤ) :
    diff i (diff j f) = diff j (diff i f) := by
  rcases eq_or_ne i j with h | h
  · subst h; rfl
  · funext v
    simp only [diff]
    rw [Function.update_comm h true true v, Function.update_comm h true false v,
        Function.update_comm h false true v, Function.update_comm h false false v]
    ring

theorem diff_self_comm {n : ℕ} (i : Fin n) (f : Config n → ℤ) :
    diff i (diff i f) = diff i (diff i f) := rfl

inductive Vtx where
  | v00 | v01 | v10 | v11
  deriving DecidableEq, Repr

inductive Edge where
  | B | T | L | R
  deriving DecidableEq, Repr

abbrev C0 := Vtx → ℤ
abbrev C1 := Edge → ℤ

def d2 (c : ℤ) : C1 := fun e =>
  match e with
  | Edge.B => c
  | Edge.R => c
  | Edge.T => -c
  | Edge.L => -c

def d1 (g : C1) : C0 := fun v =>
  match v with
  | Vtx.v00 => -(g Edge.B) - g Edge.L
  | Vtx.v10 => g Edge.B - g Edge.R
  | Vtx.v01 => -(g Edge.T) + g Edge.L
  | Vtx.v11 => g Edge.T + g Edge.R

theorem boundary_squared_zero (c : ℤ) : d1 (d2 c) = fun _ => 0 := by
  funext v
  cases v <;> simp [d1, d2]

def vertexIndicator {n : ℕ} (a w : Config n) : ℤ :=
  if w = a then 1 else 0

def faceVertex {n : ℕ} (base : Config n) (i j : Fin n) (bi bj : Bool) : Config n :=
  Function.update (Function.update base i bi) j bj

def faceBoundaryBoundary {n : ℕ} (base : Config n) (i j : Fin n) (c : ℤ) : Config n → ℤ :=
  fun w =>
    c * vertexIndicator (faceVertex base i j true false) w
      - c * vertexIndicator (faceVertex base i j false false) w
      + c * vertexIndicator (faceVertex base i j true true) w
      - c * vertexIndicator (faceVertex base i j true false) w
      - c * vertexIndicator (faceVertex base i j true true) w
      + c * vertexIndicator (faceVertex base i j false true) w
      - c * vertexIndicator (faceVertex base i j false true) w
      + c * vertexIndicator (faceVertex base i j false false) w

theorem face_boundary_squared_zero_general {n : ℕ} (base : Config n) (i j : Fin n) (c : ℤ) :
    faceBoundaryBoundary base i j c = fun _ => 0 := by
  funext w
  simp [faceBoundaryBoundary]
  ring

theorem multi_distinction_geometry :
    (∀ (n : ℕ) (i j : Fin n) (f : Config n → ℤ), diff i (diff j f) = diff j (diff i f))
      ∧ (∀ c : ℤ, d1 (d2 c) = fun _ => 0)
      ∧ (∀ (n : ℕ) (base : Config n) (i j : Fin n) (c : ℤ),
          faceBoundaryBoundary base i j c = fun _ => 0) :=
  ⟨fun _ i j f => diff_comm i j f, boundary_squared_zero,
    fun _ base i j c => face_boundary_squared_zero_general base i j c⟩

end MultiDistinctionGeometry
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
