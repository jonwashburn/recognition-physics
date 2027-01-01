import RecognitionPhysics.Derivation.Foundation.NativePhotonFieldCommutator
import RecognitionPhysics.Derivation.Foundation.NativePhotonWeightedFieldHamiltonian

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonDiagonalSources

open NativePhotonPhysicalField NativePhotonWeightedInsertion NativePhotonCreation
open NativePhotonCanonicalRelation NativePhotonFieldCommutator
open NativePhotonFieldRelativeBound
open scoped BigOperators

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem sourceFieldOnFree_add_profile {CE : ℝ} (hCE : 0 ≤ CE)
    (z w : Sector 1) (x : (freeEnergy hCE).domain) :
    sourceFieldOnFree hCE (z + w) x =
      sourceFieldOnFree hCE z x + sourceFieldOnFree hCE w x := by
  apply lp.ext
  funext n
  simp only [lp.coeFn_add, Pi.add_apply, sourceFieldOnFree_apply,
    sourceFieldValue_coordinate, _root_.map_add]
  cases n with
  | zero =>
      simp only [fieldCoordinate, annihilateSector_add_source,
        ContinuousLinearMap.add_apply]
  | succ n =>
      simp only [fieldCoordinate, createSector_add_source,
        annihilateSector_add_source, ContinuousLinearMap.add_apply]
      abel

theorem sourceFieldOnFree_real_smul_profile {CE : ℝ} (hCE : 0 ≤ CE)
    (a : ℝ) (z : Sector 1) (x : (freeEnergy hCE).domain) :
    sourceFieldOnFree hCE ((a : ℂ) • z) x =
      (a : ℂ) • sourceFieldOnFree hCE z x := by
  apply lp.ext
  funext n
  simp only [lp.coeFn_smul, Pi.smul_apply, sourceFieldOnFree_apply,
    sourceFieldValue_coordinate, _root_.map_smul]
  cases n <;>
    simp only [fieldCoordinate, createSector_smul_source,
      annihilateSector_smul_source, ContinuousLinearMap.smul_apply,
      Complex.star_def, Complex.conj_ofReal, smul_add]

theorem sourceFieldOnFree_sum_profile {CE : ℝ} (hCE : 0 ≤ CE)
    {M : Type*} (s : Finset M) (z : M → Sector 1)
    (x : (freeEnergy hCE).domain) :
    sourceFieldOnFree hCE (∑ m ∈ s, z m) x =
      ∑ m ∈ s, sourceFieldOnFree hCE (z m) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty, Complex.ofReal_zero, zero_smul] using
        sourceFieldOnFree_real_smul_profile hCE 0 (0 : Sector 1) x
  | @insert m s hm ih =>
      rw [Finset.sum_insert hm, sourceFieldOnFree_add_profile, ih,
        Finset.sum_insert hm]

end RecognitionPhysics.Derivation.Foundation.NativePhotonDiagonalSources
