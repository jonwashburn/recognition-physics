import RecognitionPhysics.Derivation.Foundation.NativePhotonRawFamilyHamiltonian
import RecognitionPhysics.Derivation.Foundation.NativePhotonSpatialPosting

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonRawSpatialAssembly

open LinearPMap NativePhotonPhysicalField NativePhotonCoupledOperator
open NativePhotonRawFamilyHamiltonian NativePhotonSpatialPosting
open scoped InnerProductSpace BigOperators

abbrev Site := Fin 3 → ℤ
abbrev Native := Fin 4 → Fin 8
abbrev Internal := HilbertProduct Native NativePhotonPhysicalField.Carrier
abbrev Spatial := NativePhotonUnboundedDirectSum.Carrier Site Internal

local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ NativePhotonPhysicalField.Carrier := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedSpace ℂ Internal := inferInstance
set_option synthInstance.maxHeartbeats 200000 in
local instance : NormedSpace ℂ Spatial := inferInstance

def positiveStep (d : Fin 3) : Site := Pi.single d 1

def shift (d : Fin 3) : Site ≃ Site := Equiv.addRight (positiveStep d)

theorem shift_apply (d : Fin 3) (r : Site) : shift d r = r + positiveStep d := rfl

variable {CE : ℝ} (hCE : 0 ≤ CE) (g : ℝ)
  (h : Site → Fin 6 → Sector 1) (ell : Site → Fin 6 → ℝ)
  (V : Site → Internal →L[ℂ] Internal)

def siteOperator (r : Site) : Internal →ₗ.[ℂ] Internal :=
  boundedPerturb
    (productOperator (fun _ : Native => hamiltonian hCE (fun _ : Fin 6 => g) (h r) (ell r)))
    (V r)

theorem siteOperator_mem_domain (r : Site) (ψ : Internal) :
    ψ ∈ (siteOperator hCE g h ell V r).domain ↔
      ∀ n : Native, ψ n ∈ (freeEnergy hCE).domain := Iff.rfl

theorem siteOperator_isSelfAdjoint
    (hV : ∀ r x y, inner ℂ (V r x) y = inner ℂ x (V r y)) (r : Site) :
    IsSelfAdjoint (siteOperator hCE g h ell V r) :=
  boundedPerturb_isSelfAdjoint _
    (productOperator_isSelfAdjoint _
      (fun _ : Native => hamiltonian_isSelfAdjoint hCE (fun _ : Fin 6 => g) (h r) (ell r)))
    (V r) (hV r)

def diagonal : Spatial →ₗ.[ℂ] Spatial :=
  NativePhotonUnboundedDirectSum.operator (siteOperator hCE g h ell V)

theorem diagonal_isSelfAdjoint
    (hV : ∀ r x y, inner ℂ (V r x) y = inner ℂ x (V r y)) :
    IsSelfAdjoint (diagonal hCE g h ell V) :=
  NativePhotonUnboundedDirectSum.operator_isSelfAdjoint _
    (siteOperator_isSelfAdjoint hCE g h ell V hV)

variable (U : Fin 3 → Site → Internal ≃ₗᵢ[ℂ] Internal)

def transport : Spatial →L[ℂ] Spatial := hopping shift U (fun _ : Fin 3 => -g)

theorem transport_apply (ψ : Spatial) (r : Site) :
    transport g U ψ r = ∑ d : Fin 3, (-g : ℂ) •
      (U d r (ψ ((shift d).symm r)) +
        (U d (shift d r)).symm (ψ (shift d r))) := by
  have he := hopping_apply shift U (fun _ : Fin 3 => -g) ψ
  have hr := congrArg (fun x : Spatial => x r) he
  simpa only [transport, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_add, Pi.add_apply, posting_apply, posting_symm_apply, Complex.ofReal_neg] using hr

theorem transport_norm_le (ψ : Spatial) : ‖transport g U ψ‖ ≤ 6 * |g| * ‖ψ‖ := by
  have hb := hopping_norm_le shift U (fun _ : Fin 3 => -g) ψ
  have hc : (2 * ∑ _d : Fin 3, |-g|) = 6 * |g| := by
    simp only [abs_neg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hc] at hb
  exact hb

def source : Spatial →ₗ.[ℂ] Spatial :=
  boundedPerturb (diagonal hCE g h ell V) (transport g U)

set_option synthInstance.maxHeartbeats 200000 in
theorem source_domain :
    (source hCE g h ell V U).domain = (diagonal hCE g h ell V).domain := rfl

theorem source_apply (ψ : (diagonal hCE g h ell V).domain) :
    source hCE g h ell V U ψ =
      diagonal hCE g h ell V ψ + transport g U (ψ : Spatial) := rfl

theorem source_isSelfAdjoint
    (hV : ∀ r x y, inner ℂ (V r x) y = inner ℂ x (V r y)) :
    IsSelfAdjoint (source hCE g h ell V U) :=
  boundedPerturb_isSelfAdjoint _ (diagonal_isSelfAdjoint hCE g h ell V hV)
    (transport g U) (hopping_symmetric shift U (fun _ : Fin 3 => -g))

end RecognitionPhysics.Derivation.Foundation.NativePhotonRawSpatialAssembly
