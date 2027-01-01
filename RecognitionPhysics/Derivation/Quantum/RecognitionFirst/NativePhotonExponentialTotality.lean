import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonClosedWeyl
import RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialSectorTotality
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# From coherent vectors to the full space

Density extends the displacement operators from their initial span
to the Hilbert space. Composition involves the cocycle defined on
the one-particle space.
-/

noncomputable section

namespace RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality

open RecognitionPhysics.Derivation.Foundation
open NativePhotonPhysicalField NativePhotonExponentialVector NativePhotonCreation
open NativePhotonCanonicalRelation NativePhotonFiniteWeyl
open scoped InnerProductSpace Topology

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

theorem exponentialSector_smul (z : ℂ) (g : Sector 1) (n : ℕ) :
    exponentialSector (z • g) n = z ^ n • exponentialSector g n := by
  induction n with
  | zero => simp [exponentialSector]
  | succ n ih =>
    simp only [exponentialSector, ih, createSector_smul_source,
      ContinuousLinearMap.smul_apply, map_smul, smul_smul, pow_succ]
    congr 1
    ring

theorem exponential_inner_hasSum (F : Carrier) (g : Sector 1) (z : ℂ) :
    HasSum (fun n => z ^ n • inner ℂ (F n) (exponentialSector g n))
      (inner ℂ F (exponentialVector (z • g))) := by
  simpa only [exponentialVector_apply, exponentialSector_smul, inner_smul_right,
    smul_eq_mul] using (lp.hasSum_inner (𝕜 := ℂ) F (exponentialVector (z • g)))

theorem exponential_orthogonal_coefficients (F : Carrier)
    (hF : ∀ g : Sector 1, inner ℂ F (exponentialVector g) = 0)
    (n : ℕ) (g : Sector 1) :
    inner ℂ (F n) (exponentialSector g n) = 0 := by
  let c : ℕ → ℂ := fun k => inner ℂ (F k) (exponentialSector g k)
  have hp : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ))
      (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    rw [hasFPowerSeriesAt_iff]
    apply Filter.Eventually.of_forall
    intro z
    simpa only [FormalMultilinearSeries.coeff_ofScalars, hF] using
      exponential_inner_hasSum F g z
  have hz := hp.eq_zero
  have hc : c = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).mp hz
  exact congrFun hc n

theorem exponential_orthogonal_eq_zero (F : Carrier)
    (hF : ∀ g : Sector 1, inner ℂ (exponentialVector g) F = 0) : F = 0 := by
  apply lp.ext
  funext n
  apply NativePhotonExponentialSectorTotality.exponentialSector_orthogonal_eq_zero n
  intro g
  exact inner_eq_zero_symm.mp (exponential_orthogonal_coefficients F
    (fun h => inner_eq_zero_symm.mp (hF h)) n g)

theorem exponentialSpan_dense : exponentialSpan.topologicalClosure = ⊤ := by
  rw [exponentialSpan_eq, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro F hF
  apply exponential_orthogonal_eq_zero F
  intro g
  exact hF _ (Submodule.subset_span ⟨g, rfl⟩)

theorem exponentialSpan_subtype_dense : DenseRange exponentialSpan.subtype := by
  simpa only [DenseRange, Submodule.coe_subtype, Subtype.range_coe_subtype,
    Set.setOf_mem_eq] using
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr exponentialSpan_dense)

def fullWeyl (z : Sector 1) : Carrier ≃ₗᵢ[ℂ] Carrier :=
  (spanWeylEquiv z).toLinearEquiv.extendOfIsometry
    exponentialSpan.subtype exponentialSpan.subtype
    exponentialSpan_subtype_dense exponentialSpan_subtype_dense (by
      intro x
      exact (spanWeyl z).norm_map x)

theorem fullWeyl_subtype (z : Sector 1) (x : exponentialSpan) :
    fullWeyl z (x : Carrier) = (spanWeyl z x : Carrier) := by
  change fullWeyl z (exponentialSpan.subtype x) = exponentialSpan.subtype (spanWeyl z x)
  rw [fullWeyl, LinearEquiv.extendOfIsometry_eq]
  rfl

theorem fullWeyl_generator (z g : Sector 1) :
    fullWeyl z (exponentialVector g) = amplitude z g • exponentialVector (g + z) := by
  exact (fullWeyl_subtype z (spanVector g)).trans (spanWeyl_generator z g)

theorem fullWeyl_zero (x : Carrier) : fullWeyl 0 x = x := by
  have h : (fun x => fullWeyl 0 x) = (fun x : Carrier => x) := by
    apply exponentialSpan_subtype_dense.equalizer (fullWeyl 0).continuous continuous_id
    funext y
    exact (fullWeyl_subtype 0 y).trans (congrArg Subtype.val (spanWeyl_zero y))
  exact congrFun h x

theorem fullWeyl_comp (z w : Sector 1) (x : Carrier) :
    fullWeyl z (fullWeyl w x) = cocycle z w • fullWeyl (z + w) x := by
  have h : (fun x => fullWeyl z (fullWeyl w x)) =
      (fun x => cocycle z w • fullWeyl (z + w) x) := by
    apply exponentialSpan_subtype_dense.equalizer
      ((fullWeyl z).continuous.comp (fullWeyl w).continuous)
      ((fullWeyl (z + w)).continuous.const_smul _)
    funext y
    change fullWeyl z (fullWeyl w (y : Carrier)) =
      cocycle z w • fullWeyl (z + w) (y : Carrier)
    rw [fullWeyl_subtype, fullWeyl_subtype, spanWeyl_comp, fullWeyl_subtype]
    rfl
  exact congrFun h x

theorem fullWeyl_symm_apply (z : Sector 1) (x : Carrier) :
    (fullWeyl z).symm x = fullWeyl (-z) x := by
  apply (fullWeyl z).injective
  rw [LinearIsometryEquiv.apply_symm_apply, fullWeyl_comp,
    cocycle_neg_right, one_smul, add_neg_cancel, fullWeyl_zero]

end RecognitionPhysics.Derivation.Quantum.RecognitionFirst.NativePhotonExponentialTotality
