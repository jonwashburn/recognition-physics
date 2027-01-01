import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Bases

namespace RecognitionPhysics.Derivation.Quantum

class RSHilbertSpace (H : Type*) extends
  SeminormedAddCommGroup H,
  InnerProductSpace ℂ H,
  CompleteSpace H,
  TopologicalSpace.SeparableSpace H

structure NormalizedState (H : Type*) [RSHilbertSpace H] where
  vec : H
  norm_one : ‖vec‖ = 1

end RecognitionPhysics.Derivation.Quantum
