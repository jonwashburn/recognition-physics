import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space

namespace RecognitionPhysics.Foundation.NativePhotonSectorOperator

open scoped InnerProductSpace ENNReal Topology
open LinearPMap

noncomputable section

variable (H : ℕ → Type*)
variable [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]

abbrev FockHilbert := lp H 2

variable {H}

def imageFamily (B : ∀ n, H n →L[ℂ] H n)
    (ψ : FockHilbert H) : ∀ n, H n := fun n => B n (ψ n)

theorem imageFamily_zero (B : ∀ n, H n →L[ℂ] H n) :
    imageFamily B (0 : FockHilbert H) = 0 := by
  funext n
  simp [imageFamily]

theorem imageFamily_add (B : ∀ n, H n →L[ℂ] H n) (ψ φ : FockHilbert H) :
    imageFamily B (ψ + φ) = imageFamily B ψ + imageFamily B φ := by
  funext n
  simp [imageFamily]

theorem imageFamily_smul (B : ∀ n, H n →L[ℂ] H n) (c : ℂ) (ψ : FockHilbert H) :
    imageFamily B (c • ψ) = c • imageFamily B ψ := by
  funext n
  simp [imageFamily]

def maximalDomain (B : ∀ n, H n →L[ℂ] H n) : Submodule ℂ (FockHilbert H) where
  carrier := {ψ | Memℓp (imageFamily B ψ) 2}
  zero_mem' := by
    change Memℓp (imageFamily B (0 : FockHilbert H)) 2
    rw [imageFamily_zero]
    exact zero_memℓp
  add_mem' := by
    intro ψ φ hψ hφ
    change Memℓp (imageFamily B (ψ + φ)) 2
    rw [imageFamily_add]
    exact Memℓp.add hψ hφ
  smul_mem' := by
    intro c ψ hψ
    change Memℓp (imageFamily B (c • ψ)) 2
    rw [imageFamily_smul]
    exact Memℓp.const_smul hψ c

@[simp] theorem mem_maximalDomain_iff (B : ∀ n, H n →L[ℂ] H n) (ψ : FockHilbert H) :
    ψ ∈ maximalDomain B ↔ Memℓp (fun n => B n (ψ n)) 2 := Iff.rfl

def sectorApply (B : ∀ n, H n →L[ℂ] H n) (ψ : maximalDomain B) : FockHilbert H :=
  ⟨imageFamily B (ψ : FockHilbert H), ψ.property⟩

@[simp] theorem sectorApply_apply (B : ∀ n, H n →L[ℂ] H n)
    (ψ : maximalDomain B) (n : ℕ) :
    sectorApply B ψ n = B n ((ψ : FockHilbert H) n) := rfl

def sectorLinear (B : ∀ n, H n →L[ℂ] H n) : maximalDomain B →ₗ[ℂ] FockHilbert H where
  toFun := sectorApply B
  map_add' := by
    intro ψ φ
    ext n
    simp [sectorApply, imageFamily]
  map_smul' := by
    intro c ψ
    ext n
    simp [sectorApply, imageFamily]

def operator (B : ∀ n, H n →L[ℂ] H n) : FockHilbert H →ₗ.[ℂ] FockHilbert H :=
  ⟨maximalDomain B, sectorLinear B⟩

@[simp] theorem operator_domain (B : ∀ n, H n →L[ℂ] H n) :
    (operator B).domain = maximalDomain B := rfl

@[simp] theorem operator_apply (B : ∀ n, H n →L[ℂ] H n)
    (ψ : (operator B).domain) (n : ℕ) :
    operator B ψ n = B n ((ψ : FockHilbert H) n) := rfl

theorem imageFamily_single (B : ∀ n, H n →L[ℂ] H n) (n : ℕ) (v : H n) :
    imageFamily B (lp.single 2 n v) = ⇑(lp.single 2 n (B n v)) := by
  funext m
  by_cases hm : m = n
  · subst m
    simp [imageFamily]
  · simp [imageFamily, Pi.single_eq_of_ne hm]

theorem single_mem_maximalDomain (B : ∀ n, H n →L[ℂ] H n) (n : ℕ) (v : H n) :
    lp.single 2 n v ∈ maximalDomain B := by
  change Memℓp (imageFamily B (lp.single 2 n v)) 2
  rw [imageFamily_single]
  exact lp.memℓp _

theorem operator_single (B : ∀ n, H n →L[ℂ] H n) (n : ℕ) (v : H n) :
    operator B ⟨lp.single 2 n v, single_mem_maximalDomain B n v⟩ =
      lp.single 2 n (B n v) := by
  apply lp.ext
  exact imageFamily_single B n v

def finiteSectorCore : Submodule ℂ (FockHilbert H) :=
  Submodule.span ℂ (Set.range fun v : Sigma H => lp.single 2 v.1 v.2)

theorem single_mem_finiteSectorCore (n : ℕ) (v : H n) :
    lp.single 2 n v ∈ finiteSectorCore (H := H) :=
  Submodule.subset_span ⟨⟨n, v⟩, rfl⟩

theorem finiteSectorCore_le_maximalDomain (B : ∀ n, H n →L[ℂ] H n) :
    finiteSectorCore (H := H) ≤ maximalDomain B := by
  apply Submodule.span_le.mpr
  rintro ψ ⟨⟨n, v⟩, rfl⟩
  exact single_mem_maximalDomain B n v

theorem finite_support_mem_maximalDomain (B : ∀ n, H n →L[ℂ] H n)
    (ψ : FockHilbert H) (hψ : Set.Finite {n | ψ n ≠ 0}) : ψ ∈ maximalDomain B := by
  change Memℓp (imageFamily B ψ) 2
  apply (memℓp_zero ?_).of_exponent_ge (zero_le _)
  apply hψ.subset
  intro n hn
  change B n (ψ n) ≠ 0 at hn
  change ψ n ≠ 0
  intro hzero
  apply hn
  simp [hzero]

theorem finiteSectorCore_dense : Dense (finiteSectorCore (H := H) : Set (FockHilbert H)) := by
  intro ψ
  apply mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top ψ)
  exact Filter.Eventually.of_forall fun s =>
    (finiteSectorCore (H := H)).sum_mem fun n _ => single_mem_finiteSectorCore n (ψ n)

theorem operator_denseDomain (B : ∀ n, H n →L[ℂ] H n) :
    Dense ((operator B).domain : Set (FockHilbert H)) :=
  Dense.mono (SetLike.coe_subset_coe.mpr (finiteSectorCore_le_maximalDomain B))
    (finiteSectorCore_dense (H := H))

theorem operator_isFormalAdjoint_self (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n, IsSelfAdjoint (B n)) : (operator B).IsFormalAdjoint (operator B) := by
  intro ψ φ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  exact (hB n).isSymmetric ((ψ : FockHilbert H) n) ((φ : FockHilbert H) n)

theorem adjoint_apply_coordinate (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n, IsSelfAdjoint (B n)) (ψ : (operator B)†.domain) (n : ℕ) :
    (operator B)† ψ n = B n ((ψ : FockHilbert H) n) := by
  apply ext_inner_right ℂ
  intro v
  have h := (LinearPMap.adjoint_isFormalAdjoint (operator_denseDomain B)) ψ
    ⟨lp.single 2 n v, single_mem_maximalDomain B n v⟩
  rw [operator_single, lp.inner_single_right, lp.inner_single_right] at h
  exact h.trans ((hB n).isSymmetric ((ψ : FockHilbert H) n) v).symm

theorem adjoint_mem_maximalDomain (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n, IsSelfAdjoint (B n)) (ψ : (operator B)†.domain) :
    (ψ : FockHilbert H) ∈ maximalDomain B := by
  have heq : imageFamily B (ψ : FockHilbert H) = ⇑((operator B)† ψ) := by
    funext n
    exact (adjoint_apply_coordinate B hB ψ n).symm
  change Memℓp (imageFamily B (ψ : FockHilbert H)) 2
  rw [heq]
  exact lp.memℓp _

theorem adjoint_apply_eq_operator (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n, IsSelfAdjoint (B n)) (ψ : (operator B)†.domain) :
    (operator B)† ψ = operator B
      ⟨(ψ : FockHilbert H), adjoint_mem_maximalDomain B hB ψ⟩ := by
  ext n
  exact adjoint_apply_coordinate B hB ψ n

theorem adjoint_le_operator (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n, IsSelfAdjoint (B n)) : (operator B)† ≤ operator B := by
  refine ⟨?_, ?_⟩
  · intro ψ hψ
    exact adjoint_mem_maximalDomain B hB ⟨ψ, hψ⟩
  · intro ψ φ hψφ
    have hφ : operator B φ = operator B
        ⟨(ψ : FockHilbert H), adjoint_mem_maximalDomain B hB ψ⟩ := by
      congr 1
      exact Subtype.ext hψφ.symm
    exact (adjoint_apply_eq_operator B hB ψ).trans hφ.symm

theorem operator_le_adjoint (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n, IsSelfAdjoint (B n)) : operator B ≤ (operator B)† :=
  (operator_isFormalAdjoint_self B hB).le_adjoint (operator_denseDomain B)

theorem operator_adjoint_eq (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n, IsSelfAdjoint (B n)) : (operator B)† = operator B :=
  le_antisymm (adjoint_le_operator B hB) (operator_le_adjoint B hB)

theorem operator_isSelfAdjoint (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n, IsSelfAdjoint (B n)) : IsSelfAdjoint (operator B) :=
  LinearPMap.isSelfAdjoint_def.mpr (operator_adjoint_eq B hB)

theorem operator_isClosed (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n, IsSelfAdjoint (B n)) : (operator B).IsClosed :=
  (operator_isSelfAdjoint B hB).isClosed

theorem operator_nonneg (B : ∀ n, H n →L[ℂ] H n)
    (hB : ∀ n (v : H n), 0 ≤ (inner ℂ v (B n v)).re)
    (ψ : (operator B).domain) :
    0 ≤ (inner ℂ (ψ : FockHilbert H) (operator B ψ)).re := by
  have hs := lp.summable_inner (𝕜 := ℂ) (ψ : FockHilbert H) (operator B ψ)
  rw [lp.inner_eq_tsum, Complex.re_tsum hs]
  exact tsum_nonneg fun n => hB n ((ψ : FockHilbert H) n)

end
end RecognitionPhysics.Foundation.NativePhotonSectorOperator
