import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Data.Complex.Basic

noncomputable section
namespace RecognitionPhysics.Derivation.ConstantsOfNature.NativeSlicedSourceGraph

variable {I E F : Type*}
variable [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

def familyGraph (A : I → F →ₗ.[ℂ] F) (S : I → E →ₗ[ℂ] F) :
    Submodule ℂ (E × E) :=
  ⨅ i, (A i).graph.comap ((S i).prodMap (S i))

theorem mem_familyGraph (A : I → F →ₗ.[ℂ] F) (S : I → E →ₗ[ℂ] F)
    (v w : E) :
    (v,w) ∈ familyGraph A S ↔ ∀ i, (S i v,S i w) ∈ (A i).graph := by
  simp only [familyGraph,Submodule.mem_iInf,Submodule.mem_comap,
    LinearMap.prodMap_apply]

def operator (A : I → F →ₗ.[ℂ] F) (S : I → E →ₗ[ℂ] F) : E →ₗ.[ℂ] E :=
  (familyGraph A S).toLinearPMap

theorem familyGraph_zero (A : I → F →ₗ.[ℂ] F) (S : I → E →ₗ[ℂ] F)
    (hsep : ∀ w : E, (∀ i, S i w = 0) → w = 0)
    (x : E × E) (hx : x ∈ familyGraph A S) (hzero : x.1 = 0) : x.2 = 0 := by
  apply hsep x.2
  intro i
  exact (A i).graph_fst_eq_zero_snd ((mem_familyGraph A S x.1 x.2).1 hx i)
    (by rw [hzero,map_zero])

theorem operator_graph (A : I → F →ₗ.[ℂ] F) (S : I → E →ₗ[ℂ] F)
    (hsep : ∀ w : E, (∀ i, S i w = 0) → w = 0) :
    (operator A S).graph = familyGraph A S :=
  Submodule.toLinearPMap_graph_eq _ (familyGraph_zero A S hsep)

theorem mem_operator_graph (A : I → F →ₗ.[ℂ] F) (S : I → E →ₗ[ℂ] F)
    (hsep : ∀ w : E, (∀ i, S i w = 0) → w = 0) (v w : E) :
    (v,w) ∈ (operator A S).graph ↔ ∀ i, (S i v,S i w) ∈ (A i).graph := by
  rw [operator_graph A S hsep]
  exact mem_familyGraph A S v w

theorem operator_domain (A : I → F →ₗ.[ℂ] F) (S : I → E →ₗ[ℂ] F)
    (hsep : ∀ w : E, (∀ i, S i w = 0) → w = 0) (v : E) :
    v ∈ (operator A S).domain ↔
      ∃ w : E, ∀ i, (S i v,S i w) ∈ (A i).graph := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr fun w => mem_operator_graph A S hsep v w

theorem operator_slice (A : I → F →ₗ.[ℂ] F) (S : I → E →ₗ[ℂ] F)
    (hsep : ∀ w : E, (∀ i, S i w = 0) → w = 0)
    (v : (operator A S).domain) (i : I) :
    (S i (v : E),S i (operator A S v)) ∈ (A i).graph :=
  (mem_operator_graph A S hsep _ _).1 ((operator A S).mem_graph v) i

theorem operator_graph_covariance
    (A B : I → F →ₗ.[ℂ] F) (S : I → E →ₗ[ℂ] F)
    (hsep : ∀ w : E, (∀ i, S i w = 0) → w = 0)
    (U : E ≃ₗ[ℂ] E) (V : I → F ≃ₗ[ℂ] F)
    (hS : ∀ i v, S i (U v) = V i (S i v))
    (hA : ∀ i x y, (x,y) ∈ (A i).graph ↔
      (V i x,V i y) ∈ (B i).graph) (v w : E) :
    (v,w) ∈ (operator A S).graph ↔
      (U v,U w) ∈ (operator B S).graph := by
  rw [mem_operator_graph A S hsep,mem_operator_graph B S hsep]
  simp only [hS]
  exact forall_congr' fun i => hA i (S i v) (S i w)

theorem domain_action_of_graph_covariance (A B : E →ₗ.[ℂ] E)
    (U : E ≃ₗ[ℂ] E)
    (h : ∀ v w, (v,w) ∈ A.graph ↔ (U v,U w) ∈ B.graph) (v : E) :
    (v ∈ A.domain ↔ U v ∈ B.domain) ∧
      ∀ hv : v ∈ A.domain, ∃ hw : U v ∈ B.domain,
        B ⟨U v,hw⟩ = U (A ⟨v,hv⟩) := by
  have hd : v ∈ A.domain ↔ U v ∈ B.domain := by
    rw [LinearPMap.mem_domain_iff,LinearPMap.mem_domain_iff]
    constructor
    · rintro ⟨w,hw⟩
      exact ⟨U w,(h v w).1 hw⟩
    · rintro ⟨w,hw⟩
      exact ⟨U.symm w,(h v (U.symm w)).2 (by
        simpa only [LinearEquiv.apply_symm_apply] using hw)⟩
  refine ⟨hd,?_⟩
  intro hv
  let hw := hd.1 hv
  refine ⟨hw,?_⟩
  exact ((B.image_iff hw).2 ((h v (A ⟨v,hv⟩)).1 (A.mem_graph ⟨v,hv⟩))).symm

end RecognitionPhysics.Derivation.ConstantsOfNature.NativeSlicedSourceGraph
end
