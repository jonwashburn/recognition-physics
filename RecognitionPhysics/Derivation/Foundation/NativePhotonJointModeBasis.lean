import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeFock
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonJointModeBasis

open NativePhotonPhysicalField
open scoped BigOperators InnerProductSpace

noncomputable section

local instance : NormedSpace ℂ (Sector 1) := inferInstance
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def jointSpan (v : ι → Sector 1) (f : κ → Sector 1) : Submodule ℂ (Sector 1) :=
  Submodule.span ℂ (Set.range v) ⊔ Submodule.span ℂ (Set.range f)

instance jointSpan_finiteDimensional (v : ι → Sector 1) (f : κ → Sector 1) :
    FiniteDimensional ℂ (jointSpan v f) := by
  letI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  letI : FiniteDimensional ℂ (Submodule.span ℂ (Set.range f)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  change FiniteDimensional ℂ
    ↥(Submodule.span ℂ (Set.range v) ⊔ Submodule.span ℂ (Set.range f))
  infer_instance

theorem variable_mem_jointSpan (v : ι → Sector 1) (f : κ → Sector 1) (j : ι) :
    v j ∈ jointSpan v f := by
  change v j ∈ Submodule.span ℂ (Set.range v) ⊔ Submodule.span ℂ (Set.range f)
  exact (show Submodule.span ℂ (Set.range v) ≤
    Submodule.span ℂ (Set.range v) ⊔ Submodule.span ℂ (Set.range f) from le_sup_left)
      (Submodule.subset_span ⟨j, rfl⟩)

theorem fixed_mem_jointSpan (v : ι → Sector 1) (f : κ → Sector 1) (k : κ) :
    f k ∈ jointSpan v f := by
  change f k ∈ Submodule.span ℂ (Set.range v) ⊔ Submodule.span ℂ (Set.range f)
  exact (show Submodule.span ℂ (Set.range f) ≤
    Submodule.span ℂ (Set.range v) ⊔ Submodule.span ℂ (Set.range f) from le_sup_right)
      (Submodule.subset_span ⟨k, rfl⟩)

def fixedInJoint (v : ι → Sector 1) (f : κ → Sector 1) (k : κ) : jointSpan v f :=
  ⟨f k, fixed_mem_jointSpan v f k⟩

@[simp] theorem fixedInJoint_coe (v : ι → Sector 1) (f : κ → Sector 1) (k : κ) :
    (fixedInJoint v f k : Sector 1) = f k := rfl

theorem fixedInJoint_orthonormal
    (v : ι → Sector 1) (f : κ → Sector 1) (hf : Orthonormal ℂ f) :
    Orthonormal ℂ (fixedInJoint v f) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  change inner ℂ (f i) (f j) = _
  exact orthonormal_iff_ite.mp hf i j

structure JointBasis (v : ι → Sector 1) (f : κ → Sector 1) where
  indices : Finset (jointSpan v f)
  isOrthonormal : Orthonormal ℂ
    (fun j : indices => ((j : jointSpan v f) : Sector 1))
  spans : Submodule.span ℂ
    (Set.range (fun j : indices => ((j : jointSpan v f) : Sector 1))) = jointSpan v f
  containsFixed : ∀ k, fixedInJoint v f k ∈ indices

theorem exists_jointBasis
    (v : ι → Sector 1) (f : κ → Sector 1) (hf : Orthonormal ℂ f) :
    Nonempty (JointBasis v f) := by
  classical
  obtain ⟨u, b, hu, hb⟩ :=
    (fixedInJoint_orthonormal v f hf).toSubtypeRange.exists_orthonormalBasis_extension
  refine ⟨⟨u, ?_, ?_, ?_⟩⟩
  · have hbu : Orthonormal ℂ (fun j : u => (j : jointSpan v f)) := by
      simpa only [hb] using b.orthonormal
    exact hbu.comp_linearIsometry (jointSpan v f).subtypeₗᵢ
  · apply (Submodule.span_range_subtype_eq_top_iff (jointSpan v f)
      (s := fun j : u => ((j : jointSpan v f) : Sector 1))
      (fun j => (j : jointSpan v f).property)).mp
    change Submodule.span ℂ (Set.range (fun j : u => (j : jointSpan v f))) = ⊤
    simpa only [OrthonormalBasis.coe_toBasis, hb] using b.toBasis.span_eq
  · intro k
    exact hu ⟨k, rfl⟩

def chooseJointBasis
    (v : ι → Sector 1) (f : κ → Sector 1) (hf : Orthonormal ℂ f) :
    JointBasis v f := Classical.choice (exists_jointBasis v f hf)

namespace JointBasis

variable {v : ι → Sector 1} {f : κ → Sector 1}

def modes (d : JointBasis v f) (j : d.indices) : Sector 1 :=
  ((j : jointSpan v f) : Sector 1)

theorem modes_orthonormal (d : JointBasis v f) : Orthonormal ℂ d.modes :=
  d.isOrthonormal

theorem modes_span_eq (d : JointBasis v f) :
    Submodule.span ℂ (Set.range d.modes) = jointSpan v f := d.spans

theorem variable_mem_modes_span (d : JointBasis v f) (j : ι) :
    v j ∈ Submodule.span ℂ (Set.range d.modes) := by
  rw [d.modes_span_eq]
  exact variable_mem_jointSpan v f j

def fixedIndex (d : JointBasis v f) (k : κ) : d.indices :=
  ⟨fixedInJoint v f k, d.containsFixed k⟩

@[simp] theorem modes_fixedIndex (d : JointBasis v f) (k : κ) :
    d.modes (d.fixedIndex k) = f k := rfl

theorem fixedIndex_injective (d : JointBasis v f) (hf : Orthonormal ℂ f) :
    Function.Injective d.fixedIndex := by
  intro k l h
  apply hf.linearIndependent.injective
  exact congrArg d.modes h

def selected (d : JointBasis v f) : Finset d.indices := by
  classical
  exact Finset.univ.filter (fun j => j ∈ Set.range d.fixedIndex)

@[simp] theorem mem_selected_iff (d : JointBasis v f) (j : d.indices) :
    j ∈ d.selected ↔ ∃ k, d.fixedIndex k = j := by
  classical
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]

def selectedModes (d : JointBasis v f) (j : d.selected) : Sector 1 :=
  d.modes (j : d.indices)

theorem selectedModes_range_eq (d : JointBasis v f) :
    Set.range d.selectedModes = Set.range f := by
  ext x
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := (d.mem_selected_iff (j : d.indices)).mp j.property
    refine ⟨k, ?_⟩
    change f k = d.modes (j : d.indices)
    rw [← hk, d.modes_fixedIndex]
  · rintro ⟨k, rfl⟩
    let j : d.selected :=
      ⟨d.fixedIndex k, (d.mem_selected_iff (d.fixedIndex k)).mpr ⟨k, rfl⟩⟩
    exact ⟨j, rfl⟩

theorem selectedModes_span_eq (d : JointBasis v f) :
    Submodule.span ℂ (Set.range d.selectedModes) = Submodule.span ℂ (Set.range f) := by
  rw [d.selectedModes_range_eq]

theorem selectedModes_orthonormal (d : JointBasis v f) :
    Orthonormal ℂ d.selectedModes :=
  d.modes_orthonormal.comp (fun j : d.selected => (j : d.indices)) Subtype.val_injective

theorem selected_mem_fixed_span (d : JointBasis v f)
    (j : d.indices) (hj : j ∈ d.selected) :
    d.modes j ∈ Submodule.span ℂ (Set.range f) := by
  obtain ⟨k, rfl⟩ := (d.mem_selected_iff j).mp hj
  exact Submodule.subset_span ⟨k, rfl⟩

theorem outside_inner_fixed_eq_zero (d : JointBasis v f)
    (j : d.indices) (hj : j ∉ d.selected) (k : κ) :
    inner ℂ (d.modes j) (f k) = 0 := by
  classical
  have hne : j ≠ d.fixedIndex k := by
    intro he
    apply hj
    exact (d.mem_selected_iff j).mpr ⟨k, he.symm⟩
  have ho := orthonormal_iff_ite.mp d.modes_orthonormal j (d.fixedIndex k)
  simpa only [d.modes_fixedIndex, if_neg hne] using ho

end JointBasis
end
end RecognitionPhysics.Derivation.Foundation.NativePhotonJointModeBasis
