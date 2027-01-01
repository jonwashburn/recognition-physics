import RecognitionPhysics.Derivation.Foundation.NativePhotonCreatorProductGram
import RecognitionPhysics.Derivation.Foundation.NativePhotonNumberOperator
import RecognitionPhysics.Derivation.Foundation.NativePhotonVacuumBound
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Basic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeFock

open NativePhotonPhysicalField NativePhotonCreatorProductGram
open RecognitionPhysics.Foundation.NativePhotonSectorOperator NativePhotonVacuumBound
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

section Occupations

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

abbrev Occupation (n : ℕ) := {ν : ι → ℕ // ∑ k, ν k = n}

variable {ι}

theorem occupation_le_total {n : ℕ} (ν : Occupation ι n) (k : ι) : ν.1 k ≤ n := by
  calc
    ν.1 k ≤ ∑ j, ν.1 j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    _ = n := ν.2

def occupationEncode {n : ℕ} (ν : Occupation ι n) : ι → Fin (n + 1) :=
  fun k => ⟨ν.1 k, Nat.lt_succ_of_le (occupation_le_total ν k)⟩

theorem occupationEncode_injective (n : ℕ) :
    Function.Injective (occupationEncode (ι := ι) (n := n)) := by
  intro ν μ h
  apply Subtype.ext
  funext k
  exact congrArg Fin.val (congrFun h k)

instance occupationFintype (n : ℕ) : Fintype (Occupation ι n) :=
  Fintype.ofInjective occupationEncode (occupationEncode_injective n)

theorem occupationCount_sum {n : ℕ} (a : Fin n → ι) :
    ∑ k, occupationCount a k = n := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv a)
  simpa only [Fintype.card_sigma, Fintype.card_fin, occupationCount] using h

def occupationOfWord {n : ℕ} (a : Fin n → ι) : Occupation ι n :=
  ⟨occupationCount a, occupationCount_sum a⟩

def occupationPositions {n : ℕ} (ν : Occupation ι n) :
    Fin n ≃ Sigma (fun k : ι => Fin (ν.1 k)) :=
  Fintype.equivOfCardEq (by
    simpa only [Fintype.card_fin, Fintype.card_sigma] using ν.2.symm)

def occupationWord {n : ℕ} (ν : Occupation ι n) : Fin n → ι :=
  fun j => (occupationPositions ν j).1

theorem occupationWord_count {n : ℕ} (ν : Occupation ι n) (k : ι) :
    occupationCount (occupationWord ν) k = ν.1 k := by
  let e : {j : Fin n // occupationWord ν j = k} ≃ Fin (ν.1 k) :=
    (Equiv.subtypeEquivOfSubtype
      (p := fun s : Sigma (fun i : ι => Fin (ν.1 i)) => s.1 = k)
      (occupationPositions ν)).trans (Equiv.sigmaSubtype k)
  calc
    occupationCount (occupationWord ν) k = Fintype.card (Fin (ν.1 k)) :=
      Fintype.card_congr e
    _ = ν.1 k := Fintype.card_fin _

@[simp] theorem occupationOfWord_occupationWord {n : ℕ} (ν : Occupation ι n) :
    occupationOfWord (occupationWord ν) = ν := by
  apply Subtype.ext
  funext k
  exact occupationWord_count ν k

theorem exists_word_of_total {n : ℕ} (ν : ι → ℕ) (hν : ∑ k, ν k = n) :
    ∃ a : Fin n → ι, occupationCount a = ν := by
  refine ⟨occupationWord ⟨ν, hν⟩, ?_⟩
  funext k
  exact occupationWord_count ⟨ν, hν⟩ k

theorem occupationWord_counts_injective (n : ℕ) :
    Function.Injective (fun ν : Occupation ι n => occupationCount (occupationWord ν)) := by
  intro ν μ h
  apply Subtype.ext
  funext k
  have hk := congrFun h k
  simpa only [occupationWord_count] using hk

theorem occupationFactorial_word {n : ℕ} (ν : Occupation ι n) :
    occupationFactorial (occupationWord ν) = ∏ k, (ν.1 k).factorial := by
  simp only [occupationFactorial, occupationWord_count]

end Occupations

section LPAssembly

variable {H G : ℕ → Type*}
variable [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
variable [∀ n, CompleteSpace (H n)]
variable [∀ n, NormedAddCommGroup (G n)] [∀ n, InnerProductSpace ℂ (G n)]
variable [∀ n, CompleteSpace (G n)]

theorem memℓp_isometry_iff (J : ∀ n, H n →ₗᵢ[ℂ] G n) (f : ∀ n, H n) :
    Memℓp (fun n => J n (f n)) 2 ↔ Memℓp f 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp, memℓp_gen_iff hp]
  simp only [LinearIsometry.norm_map]

def mapSectors (J : ∀ n, H n →ₗᵢ[ℂ] G n) (ψ : lp H 2) : lp G 2 :=
  ⟨fun n => J n (ψ n),
    (memℓp_isometry_iff J (fun n => ψ n)).mpr (lp.memℓp ψ)⟩

@[simp] theorem mapSectors_apply (J : ∀ n, H n →ₗᵢ[ℂ] G n)
    (ψ : lp H 2) (n : ℕ) : mapSectors J ψ n = J n (ψ n) := rfl

def lpIsometry (J : ∀ n, H n →ₗᵢ[ℂ] G n) : lp H 2 →ₗᵢ[ℂ] lp G 2 where
  toLinearMap :=
    { toFun := mapSectors J
      map_add' := by
        intro ψ φ
        apply lp.ext
        funext n
        change J n (ψ n + φ n) = J n (ψ n) + J n (φ n)
        exact (J n).map_add _ _
      map_smul' := by
        intro c ψ
        apply lp.ext
        funext n
        change J n (c • ψ n) = c • J n (ψ n)
        exact (J n).map_smul _ _ }
  norm_map' := by
    intro ψ
    change ‖mapSectors J ψ‖ = ‖ψ‖
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    apply tsum_congr
    intro n
    rw [mapSectors_apply, (J n).norm_map]

@[simp] theorem lpIsometry_apply (J : ∀ n, H n →ₗᵢ[ℂ] G n)
    (ψ : lp H 2) (n : ℕ) : lpIsometry J ψ n = J n (ψ n) := rfl

theorem lpIsometry_single (J : ∀ n, H n →ₗᵢ[ℂ] G n) (n : ℕ) (x : H n) :
    lpIsometry J (lp.single 2 n x) = lp.single 2 n (J n x) := by
  apply lp.ext
  funext m
  by_cases h : m = n
  · subst m
    simp only [lpIsometry_apply, lp.single_apply_self]
  · simp only [lpIsometry_apply, lp.single_apply_ne 2 n x h,
      lp.single_apply_ne 2 n (J n x) h, map_zero]

end LPAssembly

section PhysicalEmbedding

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local instance (n : ℕ) : NormedSpace ℂ (Sector n) := inferInstance
local instance : NormedSpace ℂ Carrier := inferInstance

abbrev CoefficientSector (ι : Type*) [Fintype ι] (n : ℕ) :=
  EuclideanSpace ℂ (Occupation ι n)

abbrev ModeFock (ι : Type*) [Fintype ι] [DecidableEq ι] := lp (CoefficientSector ι) 2

local instance : NormedSpace ℂ (ModeFock ι) := inferInstance

def degreeEmbedding (v : ι → Sector 1) (hv : Orthonormal ℂ v) (n : ℕ) :
    CoefficientSector ι n →ₗᵢ[ℂ] Sector n :=
  finiteModeEmbedding v hv occupationWord (occupationWord_counts_injective n)

theorem degreeEmbedding_apply (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (n : ℕ) (c : CoefficientSector ι n) :
    degreeEmbedding v hv n c =
      ∑ ν : Occupation ι n, c ν • normalizedModeProduct v (occupationWord ν) := rfl

theorem degreeEmbedding_single (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (n : ℕ) (ν : Occupation ι n) :
    degreeEmbedding v hv n (EuclideanSpace.single ν 1) =
      normalizedModeProduct v (occupationWord ν) := by
  classical
  rw [degreeEmbedding_apply]
  simp only [EuclideanSpace.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def embedding (v : ι → Sector 1) (hv : Orthonormal ℂ v) :
    ModeFock ι →ₗᵢ[ℂ] Carrier :=
  lpIsometry (degreeEmbedding v hv)

@[simp] theorem embedding_apply (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (ψ : ModeFock ι) (n : ℕ) :
    embedding v hv ψ n = degreeEmbedding v hv n (ψ n) := rfl

theorem embedding_norm (v : ι → Sector 1) (hv : Orthonormal ℂ v) (ψ : ModeFock ι) :
    ‖embedding v hv ψ‖ = ‖ψ‖ := (embedding v hv).norm_map ψ

theorem embedding_single (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (n : ℕ) (c : CoefficientSector ι n) :
    embedding v hv (lp.single 2 n c) = lp.single 2 n (degreeEmbedding v hv n c) :=
  lpIsometry_single (degreeEmbedding v hv) n c

theorem embedding_occupation (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (n : ℕ) (ν : Occupation ι n) :
    embedding v hv (lp.single 2 n (EuclideanSpace.single ν 1)) =
      lp.single 2 n (normalizedModeProduct v (occupationWord ν)) := by
  rw [embedding_single, degreeEmbedding_single]

def modeNumberSector (n : ℕ) : CoefficientSector ι n →L[ℂ] CoefficientSector ι n :=
  (n : ℂ) • ContinuousLinearMap.id ℂ (CoefficientSector ι n)

@[simp] theorem modeNumberSector_apply (n : ℕ) (c : CoefficientSector ι n) :
    modeNumberSector n c = (n : ℂ) • c := rfl

def modeNumberOperator : ModeFock ι →ₗ.[ℂ] ModeFock ι :=
  RecognitionPhysics.Foundation.NativePhotonSectorOperator.operator modeNumberSector

theorem embedding_mem_numberDomain_iff
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (ψ : ModeFock ι) :
    ψ ∈ (modeNumberOperator (ι := ι)).domain ↔
      embedding v hv ψ ∈ NativePhotonNumberOperator.numberOperator.domain := by
  change Memℓp (fun n : ℕ => (n : ℂ) • ψ n) 2 ↔
    Memℓp (fun n : ℕ => (n : ℂ) • degreeEmbedding v hv n (ψ n)) 2
  have he : (fun n : ℕ => (n : ℂ) • degreeEmbedding v hv n (ψ n)) =
      (fun n : ℕ => degreeEmbedding v hv n ((n : ℂ) • ψ n)) := by
    funext n
    exact ((degreeEmbedding v hv n).map_smul (n : ℂ) (ψ n)).symm
  rw [he]
  exact (memℓp_isometry_iff (degreeEmbedding v hv) (fun n => (n : ℂ) • ψ n)).symm

def embedNumberDomain (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (ψ : (modeNumberOperator (ι := ι)).domain) :
    NativePhotonNumberOperator.numberOperator.domain :=
  ⟨embedding v hv (ψ : ModeFock ι),
    (embedding_mem_numberDomain_iff v hv (ψ : ModeFock ι)).mp ψ.property⟩

theorem number_intertwining (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (ψ : (modeNumberOperator (ι := ι)).domain) :
    NativePhotonNumberOperator.numberOperator (embedNumberDomain v hv ψ) =
      embedding v hv (modeNumberOperator ψ) := by
  apply lp.ext
  funext n
  change (n : ℂ) • degreeEmbedding v hv n ((ψ : ModeFock ι) n) =
    degreeEmbedding v hv n ((n : ℂ) • (ψ : ModeFock ι) n)
  exact ((degreeEmbedding v hv n).map_smul (n : ℂ) ((ψ : ModeFock ι) n)).symm

theorem number_norm_intertwining (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (ψ : (modeNumberOperator (ι := ι)).domain) :
    ‖NativePhotonNumberOperator.numberOperator (embedNumberDomain v hv ψ)‖ =
      ‖modeNumberOperator ψ‖ := by
  rw [number_intertwining, embedding_norm]

def HasFiniteModeNumber (ψ : ModeFock ι) : Prop :=
  Summable (fun n : ℕ => (n : ℝ) * ‖ψ n‖ ^ 2)

def modeNumberMoment (ψ : ModeFock ι) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * ‖ψ n‖ ^ 2

theorem embedding_hasFiniteNumber_iff
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (ψ : ModeFock ι) :
    HasFiniteNumber (embedding v hv ψ) ↔ HasFiniteModeNumber ψ := by
  simp only [HasFiniteNumber, HasFiniteModeNumber, embedding_apply, LinearIsometry.norm_map]

theorem embedding_numberMoment
    (v : ι → Sector 1) (hv : Orthonormal ℂ v) (ψ : ModeFock ι) :
    numberMoment (embedding v hv ψ) = modeNumberMoment ψ := by
  simp only [numberMoment, modeNumberMoment, embedding_apply, LinearIsometry.norm_map]

theorem embedding_mem_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE)
    (v : ι → Sector 1) (hv : Orthonormal ℂ v)
    (ψ : (modeNumberOperator (ι := ι)).domain) :
    embedding v hv (ψ : ModeFock ι) ∈ (freeEnergy hCE).domain :=
  NativePhotonNumberOperator.numberOperator_domain_le_freeEnergy_domain hCE
    (embedNumberDomain v hv ψ).property

end PhysicalEmbedding

end

end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeFock
