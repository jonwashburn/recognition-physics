import RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianCharacter
import RecognitionPhysics.Cost.RawContactTail

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianFieldTargets

open MeasureTheory NativePhotonPhysicalField NativePhotonCreation NativePhotonFockOperators
open NativePhotonGaussianEmbedding
open RecognitionPhysics.Derivation.Quantum.RecognitionFirst.GaussianExponentialKernel
open RecognitionPhysics.Cost.RawContactTail

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def FieldCoordinateIdentity (u : Sector 1) (hu : ‖u‖ = 1) : Prop :=
  ∀ (ψ : Carrier) (hc : ψ ∈ (creation u).domain) (ha : ψ ∈ (annihilation u).domain),
    embedding u hu (creation u ⟨ψ, hc⟩ + annihilation u ⟨ψ, ha⟩) =ᵐ[standardGaussian]
      fun x => (x : ℂ) • embedding u hu ψ x

def RawRangeInvariant (u : Sector 1) (hu : ‖u‖ = 1) : Prop :=
  ∀ (ell scale : ℝ) (ψ : Carrier),
    MemLp (fun x : ℝ => (x : ℂ) • embedding u hu ψ x) 2 standardGaussian →
    ∃ φ : Carrier, embedding u hu φ =ᵐ[standardGaussian]
      fun x => (rawF (ell + scale * x) : ℂ) • embedding u hu ψ x

end RecognitionPhysics.Derivation.Foundation.NativePhotonGaussianFieldTargets
