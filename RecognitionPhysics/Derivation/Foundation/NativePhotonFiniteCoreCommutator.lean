import RecognitionPhysics.Derivation.Foundation.NativePhotonCreationCommutation

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteCoreCommutator

open NativePhotonPhysicalField RecognitionPhysics.Foundation.NativePhotonSectorOperator
open NativePhotonCreation NativePhotonCreationCommutation NativePhotonFockOperators
open scoped ENNReal InnerProductSpace
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
local instance : NormedSpace ℂ Carrier := inferInstance

abbrev Core := ↥(finiteSectorCore (H := Sector))

theorem finiteCore_image_of_singles (A : Carrier →ₗ.[ℂ] Carrier)
    (hd : finiteSectorCore (H := Sector) ≤ A.domain)
    (hs : ∀ n (v : Sector n),
      A ⟨lp.single 2 n v, hd (single_mem_finiteSectorCore n v)⟩ ∈
        finiteSectorCore (H := Sector)) (u : Core) :
    A ⟨(u : Carrier), hd u.property⟩ ∈ finiteSectorCore (H := Sector) := by
  rcases u with ⟨u, hu⟩
  induction hu using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨⟨n, v⟩, rfl⟩ := hu
      exact hs n v
  | zero =>
      change A 0 ∈ finiteSectorCore (H := Sector)
      rw [A.map_zero]
      exact (finiteSectorCore (H := Sector)).zero_mem
  | add x y hx hy ihx ihy =>
      change A (⟨x, hd hx⟩ + ⟨y, hd hy⟩) ∈ finiteSectorCore (H := Sector)
      rw [A.map_add]
      exact (finiteSectorCore (H := Sector)).add_mem ihx ihy
  | smul c x hx ih =>
      change A (c • ⟨x, hd hx⟩) ∈ finiteSectorCore (H := Sector)
      rw [A.map_smul]
      exact (finiteSectorCore (H := Sector)).smul_mem c ih

def onCore (A : Carrier →ₗ.[ℂ] Carrier)
    (hd : finiteSectorCore (H := Sector) ≤ A.domain)
    (hs : ∀ n (v : Sector n),
      A ⟨lp.single 2 n v, hd (single_mem_finiteSectorCore n v)⟩ ∈
        finiteSectorCore (H := Sector)) : Core →ₗ[ℂ] Core where
  toFun u := ⟨A ⟨(u : Carrier), hd u.property⟩, finiteCore_image_of_singles A hd hs u⟩
  map_add' u v := by
    apply Subtype.ext
    change A (⟨(u : Carrier), hd u.property⟩ + ⟨(v : Carrier), hd v.property⟩) = _
    exact A.map_add _ _
  map_smul' c u := by
    apply Subtype.ext
    change A (c • ⟨(u : Carrier), hd u.property⟩) = _
    exact A.map_smul c _

theorem creation_single_mem_core (g : Sector 1) (n : ℕ) (v : Sector n) :
    creation g ⟨lp.single 2 n v, finiteCore_le_creation g (single_mem_finiteSectorCore n v)⟩ ∈
      finiteSectorCore (H := Sector) := by
  change NativePhotonFockShift.raising (fun k => createSector k g) _ ∈ _
  rw [NativePhotonFockShift.raising_single]
  exact single_mem_finiteSectorCore _ _

def coreCreation (g : Sector 1) : Core →ₗ[ℂ] Core :=
  onCore (creation g) (finiteCore_le_creation g) (creation_single_mem_core g)

variable {CE : ℝ} (hCE : 0 ≤ CE)

theorem freeEnergy_single_mem_core (n : ℕ) (v : Sector n) :
    freeEnergy hCE ⟨lp.single 2 n v,
      finiteSectorCore_le_maximalDomain (energy hCE) (single_mem_finiteSectorCore n v)⟩ ∈
      finiteSectorCore (H := Sector) := by
  change RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator (energy hCE) _ ∈ _
  rw [RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_single]
  exact single_mem_finiteSectorCore _ _

def coreEnergy : Core →ₗ[ℂ] Core :=
  onCore (freeEnergy hCE) (finiteSectorCore_le_maximalDomain (energy hCE))
    (freeEnergy_single_mem_core hCE)

theorem coreEnergy_apply (u : Core) (n : ℕ) :
    (coreEnergy hCE u : Carrier) n = energy hCE n ((u : Carrier) n) := rfl

theorem coreCreation_apply_zero (g : Sector 1) (u : Core) :
    (coreCreation g u : Carrier) 0 = 0 := rfl

theorem coreCreation_apply_succ (g : Sector 1) (u : Core) (n : ℕ) :
    (coreCreation g u : Carrier) (n + 1) = createSector n g ((u : Carrier) n) := rfl

theorem coreEnergy_coreCreation (g : Sector 1) (u : Core) :
    coreEnergy hCE (coreCreation g u) =
      coreCreation (energy hCE 1 g) u + coreCreation g (coreEnergy hCE u) := by
  apply Subtype.ext
  apply lp.ext
  funext n
  cases n with
  | zero =>
      change energy hCE 0 0 = 0 + 0
      simp
  | succ n =>
      change energy hCE (n + 1) (createSector n g ((u : Carrier) n)) =
        createSector n (energy hCE 1 g) ((u : Carrier) n) +
        createSector n g (energy hCE n ((u : Carrier) n))
      exact energy_createSector hCE n g ((u : Carrier) n)

theorem weak_annihilation_identity (g : Sector 1) (u : Core)
    (v : (freeEnergy hCE).domain) (hv : (v : Carrier) ∈ (annihilation g).domain) :
    inner ℂ (coreEnergy hCE u : Carrier) (annihilation g ⟨(v : Carrier), hv⟩) +
        inner ℂ (coreCreation (energy hCE 1 g) u : Carrier) (v : Carrier) =
      inner ℂ (coreCreation g u : Carrier) (freeEnergy hCE v) := by
  have hadj : (creation g).IsFormalAdjoint (annihilation g) :=
    NativePhotonFockShift.raising_isFormalAdjoint_lowering (fun n => createSector n g)
  have he := hadj
    ⟨(coreEnergy hCE u : Carrier), finiteCore_le_creation g (coreEnergy hCE u).property⟩
    ⟨(v : Carrier), hv⟩
  have hsym : (freeEnergy hCE).IsFormalAdjoint (freeEnergy hCE) :=
    RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator_isFormalAdjoint_self (energy hCE) (energy_isSelfAdjoint hCE)
  have hs := hsym
    ⟨(coreCreation g u : Carrier),
      finiteSectorCore_le_maximalDomain (energy hCE) (coreCreation g u).property⟩ v
  change inner ℂ (coreEnergy hCE (coreCreation g u) : Carrier) (v : Carrier) = _ at hs
  change inner ℂ (coreCreation g (coreEnergy hCE u) : Carrier) (v : Carrier) = _ at he
  rw [coreEnergy_coreCreation] at hs
  simp only [Submodule.coe_add, inner_add_left] at hs
  rw [he] at hs
  exact (add_comm _ _).trans hs

end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteCoreCommutator
