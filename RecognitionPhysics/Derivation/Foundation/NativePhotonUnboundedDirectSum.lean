import RecognitionPhysics.Derivation.Foundation.NativePhotonCoupledOperator

noncomputable section

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum

open LinearPMap NativePhotonCoupledOperator
open scoped InnerProductSpace ENNReal Topology

variable {ι E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev Carrier (ι E : Type*) [NormedAddCommGroup E] := lp (fun _ : ι => E) 2

variable (A : ι → E →ₗ.[ℂ] E)

def domain : Submodule ℂ (Carrier ι E) where
  carrier := {ψ | ∃ hp : ∀ i, ψ i ∈ (A i).domain,
    Memℓp (fun i => A i ⟨ψ i, hp i⟩) 2}
  zero_mem' := by
    refine ⟨fun i => (A i).domain.zero_mem, ?_⟩
    have hz : (fun i => A i ⟨(0 : Carrier ι E) i, (A i).domain.zero_mem⟩) = 0 := by
      funext i
      exact (A i).map_zero
    rw [hz]
    exact zero_memℓp
  add_mem' := by
    rintro ψ φ ⟨hp, hψ⟩ ⟨hq, hφ⟩
    refine ⟨fun i => (A i).domain.add_mem (hp i) (hq i), ?_⟩
    convert hψ.add hφ using 1
    funext i
    exact (A i).map_add ⟨ψ i, hp i⟩ ⟨φ i, hq i⟩
  smul_mem' := by
    rintro c ψ ⟨hp, hψ⟩
    refine ⟨fun i => (A i).domain.smul_mem c (hp i), ?_⟩
    convert hψ.const_smul c using 1
    funext i
    exact (A i).map_smul c ⟨ψ i, hp i⟩

theorem component_mem (ψ : domain A) (i : ι) :
    (ψ : Carrier ι E) i ∈ (A i).domain := ψ.property.choose i

def image (ψ : domain A) : Carrier ι E :=
  ⟨fun i => A i ⟨(ψ : Carrier ι E) i, component_mem A ψ i⟩, ψ.property.choose_spec⟩

def imageLinear : domain A →ₗ[ℂ] Carrier ι E where
  toFun := image A
  map_add' := by
    intro ψ φ
    apply lp.ext
    funext i
    exact (A i).map_add ⟨(ψ : Carrier ι E) i, component_mem A ψ i⟩
      ⟨(φ : Carrier ι E) i, component_mem A φ i⟩
  map_smul' := by
    intro c ψ
    apply lp.ext
    funext i
    exact (A i).map_smul c ⟨(ψ : Carrier ι E) i, component_mem A ψ i⟩

def operator : Carrier ι E →ₗ.[ℂ] Carrier ι E := ⟨domain A, imageLinear A⟩

theorem operator_apply (ψ : (operator A).domain) (i : ι) :
    operator A ψ i = A i ⟨(ψ : Carrier ι E) i, component_mem A ψ i⟩ := rfl

variable [DecidableEq ι]

theorem single_mem_domain (i : ι) (v : (A i).domain) :
    lp.single (E := fun _ : ι => E) 2 i (v : E) ∈ (operator A).domain := by
  have hp : ∀ j, lp.single (E := fun _ : ι => E) 2 i (v : E) j ∈ (A j).domain := by
    intro j
    by_cases hj : j = i
    · subst j
      simp
    · change (Pi.single i (v : E) : ι → E) j ∈ (A j).domain
      rw [Pi.single_eq_of_ne hj]
      exact (A j).domain.zero_mem
  refine ⟨hp, ?_⟩
  have he : (fun j => A j ⟨lp.single (E := fun _ : ι => E) 2 i (v : E) j, hp j⟩) =
      ⇑(lp.single (E := fun _ : ι => E) 2 i (A i v)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [lp.single_apply, Pi.single_eq_same]
    · simp only [lp.single_apply_ne (E := fun _ : ι => E) 2 i (v : E) hj,
        lp.single_apply_ne (E := fun _ : ι => E) 2 i (A i v) hj]
      exact (A j).map_zero
  rw [he]
  exact lp.memℓp _

def single (i : ι) (v : (A i).domain) : (operator A).domain :=
  ⟨lp.single (E := fun _ : ι => E) 2 i (v : E), single_mem_domain A i v⟩

theorem operator_single (i : ι) (v : (A i).domain) :
    operator A (single A i v) = lp.single (E := fun _ : ι => E) 2 i (A i v) := by
  apply lp.ext
  funext j
  rw [operator_apply]
  by_cases hj : j = i
  · subst j
    simp only [single, lp.single_apply, Pi.single_eq_same]
  · change A j ⟨lp.single (E := fun _ : ι => E) 2 i (v : E) j, _⟩ = lp.single (E := fun _ : ι => E) 2 i (A i v) j
    simp only [lp.single_apply_ne (E := fun _ : ι => E) 2 i (v : E) hj,
      lp.single_apply_ne (E := fun _ : ι => E) 2 i (A i v) hj]
    exact (A j).map_zero

theorem operator_denseDomain (hDense : ∀ i, Dense ((A i).domain : Set E)) :
    Dense ((operator A).domain : Set (Carrier ι E)) := by
  have hs (i : ι) (v : E) : lp.single (E := fun _ : ι => E) 2 i v ∈ (domain A).topologicalClosure := by
    have hm := mem_closure_image ((lp.isometry_single (E := fun _ : ι => E) (p := 2) i).continuous.continuousAt)
      (hDense i v)
    apply closure_mono (s := (lp.single (E := fun _ : ι => E) 2 i) '' ((A i).domain : Set E)) ?_ hm
    rintro _ ⟨w, hw, rfl⟩
    exact single_mem_domain A i ⟨w, hw⟩
  intro ψ
  apply (domain A).isClosed_topologicalClosure.mem_of_tendsto
    (lp.hasSum_single ENNReal.ofNat_ne_top ψ)
  exact Filter.Eventually.of_forall fun s =>
    (domain A).topologicalClosure.sum_mem (fun i _ => hs i (ψ i))

omit [DecidableEq ι] in
theorem operator_isFormalAdjoint (hA : ∀ i, (A i).IsFormalAdjoint (A i)) :
    (operator A).IsFormalAdjoint (operator A) := by
  intro ψ φ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  exact hA i ⟨(ψ : Carrier ι E) i, component_mem A ψ i⟩
    ⟨(φ : Carrier ι E) i, component_mem A φ i⟩

variable [CompleteSpace E]

theorem adjoint_component (hA : ∀ i, IsSelfAdjoint (A i))
    (ψ : (operator A)†.domain) (i : ι) :
    ∃ hp : (ψ : Carrier ι E) i ∈ (A i).domain,
      (operator A)† ψ i = A i ⟨(ψ : Carrier ι E) i, hp⟩ := by
  have hd := operator_denseDomain A (fun j => (hA j).dense_domain)
  have hp (v : (A i).domain) :
      inner ℂ ((operator A)† ψ i) (v : E) = inner ℂ ((ψ : Carrier ι E) i) (A i v) := by
    have ht := LinearPMap.adjoint_isFormalAdjoint hd ψ (single A i v)
    change inner ℂ ((operator A)† ψ) (lp.single (E := fun _ : ι => E) 2 i (v : E)) =
      inner ℂ (ψ : Carrier ι E) (operator A (single A i v)) at ht
    rw [operator_single, lp.inner_single_right, lp.inner_single_right] at ht
    exact ht
  have hm : (ψ : Carrier ι E) i ∈ (A i)†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists _ ⟨(operator A)† ψ i, hp⟩
  have he := LinearPMap.adjoint_apply_eq (hA i).dense_domain
    ⟨(ψ : Carrier ι E) i, hm⟩ hp
  have ha : (A i)† = A i := LinearPMap.isSelfAdjoint_def.mp (hA i)
  have hi : (ψ : Carrier ι E) i ∈ (A i).domain := by simpa only [ha] using hm
  refine ⟨hi, ?_⟩
  have hmap : (A i)† ⟨(ψ : Carrier ι E) i, hm⟩ = A i ⟨(ψ : Carrier ι E) i, hi⟩ :=
    (le_of_eq ha : (A i)† ≤ A i).2 rfl
  exact he.symm.trans hmap

theorem adjoint_mem_and_apply (hA : ∀ i, IsSelfAdjoint (A i))
    (ψ : (operator A)†.domain) :
    ∃ hp : (ψ : Carrier ι E) ∈ (operator A).domain,
      (operator A)† ψ = operator A ⟨(ψ : Carrier ι E), hp⟩ := by
  choose hm he using adjoint_component A hA ψ
  have hs : Memℓp (fun i => A i ⟨(ψ : Carrier ι E) i, hm i⟩) 2 := by
    have heq : (fun i => A i ⟨(ψ : Carrier ι E) i, hm i⟩) = ⇑((operator A)† ψ) :=
      funext (fun i => (he i).symm)
    rw [heq]
    exact lp.memℓp _
  refine ⟨⟨hm, hs⟩, ?_⟩
  apply lp.ext
  exact funext he

theorem operator_isSelfAdjoint (hA : ∀ i, IsSelfAdjoint (A i)) :
    IsSelfAdjoint (operator A) := by
  have hd := operator_denseDomain A (fun i => (hA i).dense_domain)
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · refine ⟨fun ψ hψ => (adjoint_mem_and_apply A hA ⟨ψ, hψ⟩).choose, ?_⟩
    intro ψ φ hψφ
    obtain ⟨hp, he⟩ := adjoint_mem_and_apply A hA ψ
    have hv : (⟨(ψ : Carrier ι E), hp⟩ : (operator A).domain) = φ :=
      Subtype.ext hψφ
    exact he.trans (congrArg (operator A) hv)
  · exact (operator_isFormalAdjoint A (fun i => selfAdjoint_formal _ (hA i))).le_adjoint hd

end RecognitionPhysics.Derivation.Foundation.NativePhotonUnboundedDirectSum
