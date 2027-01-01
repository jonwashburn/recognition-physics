import RecognitionPhysics.Derivation.Foundation.NativePhotonFockShift
import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationVacuum

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFockOperators

open LinearPMap NativePhotonPhysicalField NativePhotonCreation
open scoped ENNReal InnerProductSpace Topology

noncomputable section

def creation (g : Sector 1) : Carrier →ₗ.[ℂ] Carrier :=
  NativePhotonFockShift.raising (fun n => createSector n g)

def annihilation (g : Sector 1) : Carrier →ₗ.[ℂ] Carrier :=
  NativePhotonFockShift.lowering (fun n => createSector n g)

theorem creation_domain (g : Sector 1) (ψ : Carrier) :
    ψ ∈ (creation g).domain ↔
      Memℓp (NativePhotonFockShift.raiseFamily (fun n => createSector n g) ψ) 2 :=
  Iff.rfl

theorem annihilation_domain (g : Sector 1) (ψ : Carrier) :
    ψ ∈ (annihilation g).domain ↔
      Memℓp (fun n => annihilateSector n g (ψ (n + 1))) 2 :=
  Iff.rfl

@[simp] theorem creation_apply_zero (g : Sector 1) (ψ : (creation g).domain) :
    creation g ψ 0 = 0 := rfl

@[simp] theorem creation_apply_succ (g : Sector 1) (ψ : (creation g).domain) (n : ℕ) :
    creation g ψ (n + 1) = createSector n g ((ψ : Carrier) n) := rfl

@[simp] theorem annihilation_apply (g : Sector 1) (ψ : (annihilation g).domain) (n : ℕ) :
    annihilation g ψ n = annihilateSector n g ((ψ : Carrier) (n + 1)) := rfl

theorem finiteCore_le_creation (g : Sector 1) :
    RecognitionPhysics.Foundation.NativePhotonSectorOperator.finiteSectorCore (H := Sector) ≤ (creation g).domain :=
  NativePhotonFockShift.finiteCore_le_raising _

theorem finiteCore_le_annihilation (g : Sector 1) :
    RecognitionPhysics.Foundation.NativePhotonSectorOperator.finiteSectorCore (H := Sector) ≤ (annihilation g).domain :=
  NativePhotonFockShift.finiteCore_le_lowering _

theorem creation_denseDomain (g : Sector 1) :
    Dense ((creation g).domain : Set Carrier) :=
  NativePhotonFockShift.raising_denseDomain _

theorem annihilation_denseDomain (g : Sector 1) :
    Dense ((annihilation g).domain : Set Carrier) :=
  NativePhotonFockShift.lowering_denseDomain _

theorem creation_adjoint (g : Sector 1) : (creation g)† = annihilation g :=
  NativePhotonFockShift.raising_adjoint_eq_lowering _

theorem annihilation_adjoint (g : Sector 1) : (annihilation g)† = creation g :=
  NativePhotonFockShift.lowering_adjoint_eq_raising _

theorem creation_isClosed (g : Sector 1) : (creation g).IsClosed :=
  NativePhotonFockShift.raising_isClosed _

theorem annihilation_isClosed (g : Sector 1) : (annihilation g).IsClosed :=
  NativePhotonFockShift.lowering_isClosed _

theorem vacuum_mem_creation (g : Sector 1) :
    NativePhotonPhysicalVacuum.vacuum ∈ (creation g).domain :=
  NativePhotonFockShift.single_mem_raising _ 0 NativePhotonPhysicalVacuum.vacuumSector

theorem vacuum_mem_annihilation (g : Sector 1) :
    NativePhotonPhysicalVacuum.vacuum ∈ (annihilation g).domain :=
  NativePhotonFockShift.single_mem_lowering _ 0 NativePhotonPhysicalVacuum.vacuumSector

theorem creation_vacuum (g : Sector 1) :
    creation g ⟨NativePhotonPhysicalVacuum.vacuum, vacuum_mem_creation g⟩ =
      lp.single 2 1 g := by
  change NativePhotonFockShift.raising (fun n => createSector n g)
    ⟨lp.single 2 0 NativePhotonPhysicalVacuum.vacuumSector, _⟩ = _
  rw [NativePhotonFockShift.raising_single,
    NativePhotonCreationVacuum.createSector_vacuum]

theorem annihilation_vacuum (g : Sector 1) :
    annihilation g ⟨NativePhotonPhysicalVacuum.vacuum, vacuum_mem_annihilation g⟩ = 0 :=
  NativePhotonFockShift.lowering_single_zero _ NativePhotonPhysicalVacuum.vacuumSector

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFockOperators
