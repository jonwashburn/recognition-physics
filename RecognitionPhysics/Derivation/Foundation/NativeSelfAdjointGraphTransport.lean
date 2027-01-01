import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowDomain
import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowContinuity
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointGraphTransport
open Filter
open NativeSelfAdjointFlowGroup NativeSelfAdjointFlowDomain NativeSelfAdjointFlowContinuity
open scoped Topology
set_option maxHeartbeats 3000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def graphDomain (A : E →ₗ.[ℂ] E) (p : A.graph) : A.domain :=
  ⟨(p : E × E).1,LinearPMap.mem_domain_of_mem_graph p.property⟩

theorem graph_second (A : E →ₗ.[ℂ] E) (p : A.graph) :
    A (graphDomain A p) = (p : E × E).2 := by
  obtain ⟨x,hx⟩ := A.mem_graph_iff'.mp p.property
  have he : graphDomain A p=x := Subtype.ext (congrArg Prod.fst hx).symm
  rw [he]
  exact congrArg Prod.snd hx

theorem graph_first_injective (A : E →ₗ.[ℂ] E) :
    Function.Injective (fun p : A.graph => (p : E × E).1) := by
  intro p q h
  exact Subtype.ext (Prod.ext h (A.mem_graph_snd_inj' p.property q.property h))

theorem graph_norm (A : E →ₗ.[ℂ] E) (p : A.graph) :
    ‖p‖=max ‖(p : E × E).1‖ ‖A (graphDomain A p)‖ := by
  rw [graph_second]
  rfl

def graphLinearLift (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain) : A.graph →ₗ[ℂ] A.graph where
  toFun p := ⟨(V (p : E × E).1,A ⟨V (p : E × E).1,hdom (graphDomain A p)⟩),
    A.mem_graph ⟨V (p : E × E).1,hdom (graphDomain A p)⟩⟩
  map_add' p q := by
    apply graph_first_injective A
    exact V.map_add _ _
  map_smul' c p := by
    apply graph_first_injective A
    exact V.map_smul c _

theorem graphLinearLift_first (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain) (p : A.graph) :
    (graphLinearLift A V hdom p : E × E).1=V (p : E × E).1 := rfl

theorem graphLinearLift_seq_closed (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain)
    (u : ℕ → A.graph) (x y : A.graph)
    (hu : Tendsto u atTop (𝓝 x))
    (hv : Tendsto (graphLinearLift A V hdom ∘ u) atTop (𝓝 y)) :
    y=graphLinearLift A V hdom x := by
  let F : A.graph →L[ℂ] E := (ContinuousLinearMap.fst ℂ E E).comp A.graph.subtypeL
  have h1 := F.continuous.continuousAt.tendsto.comp hv
  have h2 := V.continuous.continuousAt.tendsto.comp
    (F.continuous.continuousAt.tendsto.comp hu)
  apply graph_first_injective A
  exact tendsto_nhds_unique h1 h2

def graphLift (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (V : E →L[ℂ] E)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain) : A.graph →L[ℂ] A.graph := by
  letI : CompleteSpace A.graph := IsClosed.completeSpace_coe (hs := hA.isClosed)
  exact ContinuousLinearMap.ofSeqClosedGraph (graphLinearLift_seq_closed A V hdom)

theorem graphLift_first (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (V : E →L[ℂ] E)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain) (p : A.graph) :
    (graphLift A hA V hdom p : E × E).1=V (p : E × E).1 := rfl

theorem graphLift_norm_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (V : E →L[ℂ] E)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain) (x : A.domain) :
    max ‖V (x : E)‖ ‖A ⟨V (x : E),hdom x⟩‖ ≤
      ‖graphLift A hA V hdom‖ * max ‖(x : E)‖ ‖A x‖ :=
  (graphLift A hA V hdom).le_opNorm ⟨((x : E),A x),A.mem_graph x⟩

theorem graphLift_generator_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (V : E →L[ℂ] E)
    (hdom : ∀ x : A.domain, V (x : E) ∈ A.domain) (x : A.domain) :
    ‖A ⟨V (x : E),hdom x⟩‖ ≤
      ‖graphLift A hA V hdom‖ * max ‖(x : E)‖ ‖A x‖ :=
  (le_max_right _ _).trans (graphLift_norm_bound A hA V hdom x)

def graphFlow (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) : A.graph →L[ℂ] A.graph :=
  graphLift A hA (unitaryFlow A hA t).toLinearIsometry.toContinuousLinearMap
    (unitaryFlow_mem_domain A hA t)

theorem graphFlow_second (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) (p : A.graph) :
    (graphFlow A hA t p : E × E).2=unitaryFlow A hA t (p : E × E).2 := by
  change A ⟨unitaryFlow A hA t (p : E × E).1,_⟩=_
  exact (unitaryFlow_generator_commute A hA t (graphDomain A p)).trans
    (congrArg (unitaryFlow A hA t) (graph_second A p))

theorem graphFlow_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (t : ℝ) (p : A.graph) :
    ‖graphFlow A hA t p‖=‖p‖ := by
  change max ‖(graphFlow A hA t p : E × E).1‖ ‖(graphFlow A hA t p : E × E).2‖ =
    max ‖(p : E × E).1‖ ‖(p : E × E).2‖
  rw [graphFlow_second]
  change max ‖unitaryFlow A hA t (p : E × E).1‖
    ‖unitaryFlow A hA t (p : E × E).2‖=_
  rw [(unitaryFlow A hA t).norm_map,(unitaryFlow A hA t).norm_map]

theorem graphFlow_continuous (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (p : A.graph) :
    Continuous (fun t => graphFlow A hA t p) := by
  have hc : Continuous (fun t =>
      (unitaryFlow A hA t (p : E × E).1,unitaryFlow A hA t (p : E × E).2)) :=
    (unitaryFlow_continuous A hA _).prodMk (unitaryFlow_continuous A hA _)
  have he : (fun t => (graphFlow A hA t p : E × E)) =
      (fun t => (unitaryFlow A hA t (p : E × E).1,unitaryFlow A hA t (p : E × E).2)) := by
    funext t
    exact Prod.ext rfl (graphFlow_second A hA t p)
  exact (show Continuous (fun t => (graphFlow A hA t p : E × E)) from
    by simpa only [← he] using hc).subtype_mk _

theorem graphFlow_group (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (s t : ℝ) (p : A.graph) :
    graphFlow A hA (s+t) p=graphFlow A hA s (graphFlow A hA t p) := by
  apply graph_first_injective A
  exact unitaryFlow_add A hA s t (p : E × E).1

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointGraphTransport
