import RecognitionPhysics.Derivation.Foundation.NativePhotonRawSpatialAssembly

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonAtomicBondContrast

open LinearPMap NativePhotonRawSpatialAssembly NativePhotonUnboundedDirectSum
open scoped InnerProductSpace BigOperators

local instance (n : ℕ) : NormedSpace ℂ (NativePhotonPhysicalField.Sector n) := inferInstance
local instance : NormedSpace ℂ NativePhotonPhysicalField.Carrier := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedSpace ℂ Internal := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedSpace ℂ Spatial := inferInstance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def energy (A : E →ₗ.[ℂ] E) (ψ : A.domain) : ℝ :=
  (inner ℂ (ψ : E) (A ψ)).re

def sourceSingle {CE : ℝ} (hCE : 0 ≤ CE) (g : ℝ)
    (h : Site → Fin 6 → NativePhotonPhysicalField.Sector 1)
    (ell : Site → Fin 6 → ℝ) (V : Site → Internal →L[ℂ] Internal)
    (U : Fin 3 → Site → Internal ≃ₗᵢ[ℂ] Internal)
    (r : Site) (v : (siteOperator hCE g h ell V r).domain) :
    (source hCE g h ell V U).domain := by
  refine ⟨lp.single 2 r (v : Internal), ?_⟩
  rw [source_domain]
  exact NativePhotonUnboundedDirectSum.single_mem_domain
    (siteOperator hCE g h ell V) r v

theorem sourceSingle_coe {CE : ℝ} (hCE : 0 ≤ CE) (g : ℝ)
    (h : Site → Fin 6 → NativePhotonPhysicalField.Sector 1)
    (ell : Site → Fin 6 → ℝ) (V : Site → Internal →L[ℂ] Internal)
    (U : Fin 3 → Site → Internal ≃ₗᵢ[ℂ] Internal)
    (r : Site) (v : (siteOperator hCE g h ell V r).domain) :
    (sourceSingle hCE g h ell V U r v : Spatial) = lp.single 2 r (v : Internal) := rfl

end RecognitionPhysics.Derivation.Foundation.NativePhotonAtomicBondContrast
end
