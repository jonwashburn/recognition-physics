import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialGram
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Displacements on the exponential span

The construction checks independence from the presentation of
a vector before passing to the induced isometry.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl

open RecognitionPhysics.Derivation.Foundation
open NativePhotonPhysicalField NativePhotonExponentialVector NativePhotonExponentialGram
open scoped BigOperators InnerProductSpace

local instance (i : ℕ) : NormedSpace ℂ (Sector i) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

def amplitude (z g : Sector 1) : ℂ :=
  Complex.exp (-inner ℂ z z / 2 - inner ℂ z g)

def shifted (z g : Sector 1) : Carrier :=
  amplitude z g • exponentialVector (g + z)

theorem scalar_gram (z g h : Sector 1) :
    (starRingEnd ℂ) (amplitude z g) *
        (amplitude z h * Complex.exp (inner ℂ (g + z) (h + z))) =
      Complex.exp (inner ℂ g h) := by
  unfold amplitude
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [map_sub, map_neg, map_div₀, map_ofNat,
    inner_conj_symm, inner_add_left, inner_add_right]
  ring

theorem shifted_inner (z g h : Sector 1) :
    inner ℂ (shifted z g) (shifted z h) =
      inner ℂ (exponentialVector g) (exponentialVector h) := by
  simp only [shifted, inner_smul_left, inner_smul_right, exponentialVector_inner]
  simpa only [mul_left_comm] using scalar_gram z g h

abbrev Coefficients := Sector 1 →₀ ℂ

def synthesis : Coefficients →ₗ[ℂ] Carrier :=
  Finsupp.linearCombination ℂ exponentialVector

def shiftedSynthesis (z : Sector 1) : Coefficients →ₗ[ℂ] Carrier :=
  Finsupp.linearCombination ℂ (shifted z)

theorem synthesis_inner (z : Sector 1) (a b : Coefficients) :
    inner ℂ (shiftedSynthesis z a) (shiftedSynthesis z b) =
      inner ℂ (synthesis a) (synthesis b) := by
  simp only [synthesis, shiftedSynthesis, Finsupp.linearCombination_apply,
    Finsupp.sum_inner, Finsupp.inner_sum, shifted_inner]

theorem synthesis_ker_le (z : Sector 1) :
    LinearMap.ker synthesis ≤ LinearMap.ker (shiftedSynthesis z) := by
  intro a ha
  change synthesis a = 0 at ha
  change shiftedSynthesis z a = 0
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [synthesis_inner, ha, inner_zero_left]

theorem synthesis_ker_eq (z : Sector 1) :
    LinearMap.ker (shiftedSynthesis z) = LinearMap.ker synthesis := by
  apply le_antisymm
  · intro a ha
    change shiftedSynthesis z a = 0 at ha
    change synthesis a = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← synthesis_inner z, ha, inner_zero_left]
  · exact synthesis_ker_le z

abbrev exponentialSpan : Submodule ℂ Carrier := LinearMap.range synthesis

theorem exponentialSpan_eq :
    exponentialSpan = Submodule.span ℂ (Set.range exponentialVector) :=
  Finsupp.range_linearCombination ℂ

def finiteWeyl (z : Sector 1) : exponentialSpan →ₗ[ℂ] Carrier :=
  ((LinearMap.ker synthesis).liftQ (shiftedSynthesis z) (synthesis_ker_le z)).comp
    synthesis.quotKerEquivRange.symm.toLinearMap

theorem finiteWeyl_apply_synthesis (z : Sector 1) (a : Coefficients) :
    finiteWeyl z ⟨synthesis a, ⟨a, rfl⟩⟩ = shiftedSynthesis z a := by
  change (LinearMap.ker synthesis).liftQ (shiftedSynthesis z) (synthesis_ker_le z)
    (synthesis.quotKerEquivRange.symm ⟨synthesis a, ⟨a, rfl⟩⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

theorem finiteWeyl_inner (z : Sector 1) (x y : exponentialSpan) :
    inner ℂ (finiteWeyl z x) (finiteWeyl z y) = inner ℂ x y := by
  rcases x with ⟨x, a, rfl⟩
  rcases y with ⟨y, b, rfl⟩
  change inner ℂ (finiteWeyl z ⟨synthesis a, _⟩) (finiteWeyl z ⟨synthesis b, _⟩) =
    inner ℂ (synthesis a) (synthesis b)
  rw [finiteWeyl_apply_synthesis, finiteWeyl_apply_synthesis]
  exact synthesis_inner z a b

def finiteWeylIsometry (z : Sector 1) : exponentialSpan →ₗᵢ[ℂ] Carrier where
  __ := finiteWeyl z
  norm_map' x := by
    have h := finiteWeyl_inner z x x
    simp only [inner_self_eq_norm_sq_to_K] at h
    have hs : ‖finiteWeyl z x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    nlinarith [norm_nonneg (finiteWeyl z x), norm_nonneg x]

theorem shifted_mem (z g : Sector 1) : shifted z g ∈ exponentialSpan := by
  rw [exponentialSpan_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g + z, rfl⟩)

theorem shiftedSynthesis_mem (z : Sector 1) (a : Coefficients) :
    shiftedSynthesis z a ∈ exponentialSpan := by
  classical
  change (∑ g ∈ a.support, a g • shifted z g) ∈ exponentialSpan
  apply Submodule.sum_mem
  intro g hg
  exact Submodule.smul_mem _ _ (shifted_mem z g)

theorem finiteWeyl_mem (z : Sector 1) (x : exponentialSpan) :
    finiteWeyl z x ∈ exponentialSpan := by
  rcases x with ⟨x, a, rfl⟩
  rw [finiteWeyl_apply_synthesis]
  exact shiftedSynthesis_mem z a

def spanWeylLinear (z : Sector 1) : exponentialSpan →ₗ[ℂ] exponentialSpan :=
  LinearMap.codRestrict exponentialSpan (finiteWeyl z) (finiteWeyl_mem z)

def spanWeyl (z : Sector 1) : exponentialSpan →ₗᵢ[ℂ] exponentialSpan where
  __ := spanWeylLinear z
  norm_map' x := (finiteWeylIsometry z).norm_map x

def spanVector (g : Sector 1) : exponentialSpan :=
  ⟨exponentialVector g, by
    rw [exponentialSpan_eq]
    exact Submodule.subset_span ⟨g, rfl⟩⟩

theorem spanWeyl_generator (z g : Sector 1) :
    (spanWeyl z (spanVector g) : Carrier) =
      amplitude z g • exponentialVector (g + z) := by
  change finiteWeyl z (spanVector g) = _
  have hx : spanVector g =
      ⟨synthesis (Finsupp.single g 1), ⟨Finsupp.single g 1, rfl⟩⟩ := by
    apply Subtype.ext
    simp only [spanVector, synthesis, Finsupp.linearCombination_single, one_smul]
  rw [hx, finiteWeyl_apply_synthesis]
  simp only [shiftedSynthesis, Finsupp.linearCombination_single, one_smul, shifted]

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonFiniteWeyl
