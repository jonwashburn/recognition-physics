import RecognitionPhysics.Derivation.Foundation.NativePhotonSourceHamiltonian
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Group.Continuity

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCore

open Filter LinearPMap RecognitionPhysics.Foundation.NativePhotonSectorOperator
open NativePhotonPhysicalField NativePhotonFieldRelativeBound
open NativePhotonSourceHamiltonian NativePhotonNeumannPerturbation
open scoped BigOperators ENNReal Topology InnerProductSpace

noncomputable section

section RelativePerturbation

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {α : Type*}

omit [CompleteSpace E] in

theorem relative_value_tendsto
    (A : E →ₗ.[ℂ] E) (V : A.domain →ₗ[ℂ] E)
    (a b : ℝ)
    (hBound : ∀ x : A.domain, ‖V x‖ ≤ a * ‖A x‖ + b * ‖(x : E)‖)
    {l : Filter α} (u : α → A.domain) (x : A.domain)
    (hu : Tendsto (fun n => (u n : E)) l (𝓝 (x : E)))
    (hAu : Tendsto (fun n => A (u n)) l (𝓝 (A x))) :
    Tendsto (fun n => V (u n)) l (𝓝 (V x)) := by
  have hLimit : Tendsto
      (fun n => a * ‖A (u n) - A x‖ + b * ‖(u n : E) - (x : E)‖)
      l (𝓝 (0 : ℝ)) := by
    have h₁ := (hAu.sub (tendsto_const_nhds (x := A x))).norm
    have h₂ := (hu.sub (tendsto_const_nhds (x := (x : E)))).norm
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using
      (h₁.const_mul a).add (h₂.const_mul b)
  have hDiff : Tendsto (fun n => V (u n) - V x) l (𝓝 (0 : E)) := by
    apply squeeze_zero_norm (fun n => ?_) hLimit
    have h := hBound (u n - x)
    have hA : A (u n - x) = A (u n) - A x :=
      A.toFun.map_sub (u n) x
    rw [V.map_sub, hA, Submodule.coe_sub] at h
    exact h
  have h := hDiff.add
    (tendsto_const_nhds : Tendsto (fun _ : α => V x) l (𝓝 (V x)))
  simpa only [sub_add_cancel, zero_add] using h

omit [CompleteSpace E] in

theorem relative_perturbed_tendsto
    (A : E →ₗ.[ℂ] E) (V : A.domain →ₗ[ℂ] E)
    (a b : ℝ)
    (hBound : ∀ x : A.domain, ‖V x‖ ≤ a * ‖A x‖ + b * ‖(x : E)‖)
    {l : Filter α} (u : α → A.domain) (x : A.domain)
    (hu : Tendsto (fun n => (u n : E)) l (𝓝 (x : E)))
    (hAu : Tendsto (fun n => A (u n)) l (𝓝 (A x))) :
    Tendsto (fun n => perturbed A V (u n)) l (𝓝 (perturbed A V x)) :=
  hAu.add (relative_value_tendsto A V a b hBound u x hu hAu)

end RelativePerturbation

section Sectors

variable {H : ℕ → Type*}
variable [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]

def truncate (R : ℕ) (ψ : FockHilbert H) : FockHilbert H :=
  ∑ n ∈ Finset.range R, lp.single 2 n (ψ n)

theorem truncate_mem_finiteSectorCore (R : ℕ) (ψ : FockHilbert H) :
    truncate R ψ ∈ finiteSectorCore (H := H) := by
  exact (finiteSectorCore (H := H)).sum_mem fun n _ =>
    single_mem_finiteSectorCore n (ψ n)

def truncateDomain (B : ∀ n, H n →L[ℂ] H n) (R : ℕ)
    (ψ : FockHilbert H) : (operator B).domain :=
  ∑ n ∈ Finset.range R,
    (⟨lp.single 2 n (ψ n), single_mem_maximalDomain B n (ψ n)⟩ :
      (operator B).domain)

@[simp] theorem truncateDomain_coe
    (B : ∀ n, H n →L[ℂ] H n) (R : ℕ) (ψ : FockHilbert H) :
    (truncateDomain B R ψ : FockHilbert H) = truncate R ψ := by
  simp [truncateDomain, truncate]

theorem truncateDomain_mem_core
    (B : ∀ n, H n →L[ℂ] H n) (R : ℕ) (ψ : FockHilbert H) :
    (truncateDomain B R ψ : FockHilbert H) ∈ finiteSectorCore (H := H) := by
  rw [truncateDomain_coe]
  exact truncate_mem_finiteSectorCore R ψ

omit [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)] in

theorem truncate_tendsto (ψ : FockHilbert H) :
    Tendsto (fun R => truncate R ψ) atTop (𝓝 ψ) := by
  exact (lp.hasSum_single ENNReal.ofNat_ne_top ψ).tendsto_sum_nat

theorem operator_truncateDomain
    (B : ∀ n, H n →L[ℂ] H n) (R : ℕ) (ψ : (operator B).domain) :
    operator B (truncateDomain B R (ψ : FockHilbert H)) =
      truncate R (operator B ψ) := by
  change (operator B).toFun
      (∑ n ∈ Finset.range R,
        (⟨lp.single 2 n ((ψ : FockHilbert H) n),
          single_mem_maximalDomain B n ((ψ : FockHilbert H) n)⟩ :
          (operator B).domain)) = _
  rw [map_sum]
  change (∑ n ∈ Finset.range R,
      operator B ⟨lp.single 2 n ((ψ : FockHilbert H) n),
        single_mem_maximalDomain B n ((ψ : FockHilbert H) n)⟩) = _
  simp only [operator_single, truncate, operator_apply]

theorem truncateDomain_tendsto
    (B : ∀ n, H n →L[ℂ] H n) (ψ : (operator B).domain) :
    Tendsto (fun R => (truncateDomain B R (ψ : FockHilbert H) : FockHilbert H))
      atTop (𝓝 (ψ : FockHilbert H)) := by
  simpa only [truncateDomain_coe] using truncate_tendsto (ψ : FockHilbert H)

theorem operator_truncateDomain_tendsto
    (B : ∀ n, H n →L[ℂ] H n) (ψ : (operator B).domain) :
    Tendsto (fun R => operator B (truncateDomain B R (ψ : FockHilbert H)))
      atTop (𝓝 (operator B ψ)) := by
  simpa only [operator_truncateDomain] using truncate_tendsto (operator B ψ)

theorem truncate_graph_tendsto
    (B : ∀ n, H n →L[ℂ] H n) (ψ : (operator B).domain) :
    Tendsto (fun R =>
      ((truncateDomain B R (ψ : FockHilbert H) : FockHilbert H),
        operator B (truncateDomain B R (ψ : FockHilbert H))))
      atTop (𝓝 ((ψ : FockHilbert H), operator B ψ)) :=
  (truncateDomain_tendsto B ψ).prodMk_nhds
    (operator_truncateDomain_tendsto B ψ)

def finiteCoreGraph (T : FockHilbert H →ₗ.[ℂ] FockHilbert H) :
    Set (FockHilbert H × FockHilbert H) :=
  {p | ∃ ψ : T.domain,
    (ψ : FockHilbert H) ∈ finiteSectorCore (H := H) ∧
      ((ψ : FockHilbert H), T ψ) = p}

omit [∀ n, CompleteSpace (H n)] in
theorem finiteCoreGraph_subset_graph (T : FockHilbert H →ₗ.[ℂ] FockHilbert H) :
    finiteCoreGraph T ⊆ (T.graph : Set (FockHilbert H × FockHilbert H)) := by
  rintro p ⟨ψ, _, rfl⟩
  exact T.mem_graph ψ

theorem closure_finiteCoreGraph_operator
    (B : ∀ n, H n →L[ℂ] H n) (hB : ∀ n, IsSelfAdjoint (B n)) :
    closure (finiteCoreGraph (operator B)) =
      ((operator B).graph : Set (FockHilbert H × FockHilbert H)) := by
  apply Set.Subset.antisymm
  · have hClosed : _root_.IsClosed
        ((operator B).graph : Set (FockHilbert H × FockHilbert H)) :=
      operator_isClosed B hB
    exact hClosed.closure_subset_iff.mpr (finiteCoreGraph_subset_graph _)
  · intro p hp
    obtain ⟨ψ, rfl⟩ := (LinearPMap.mem_graph_iff' (operator B)).mp hp
    apply mem_closure_of_tendsto (truncate_graph_tendsto B ψ)
    exact Eventually.of_forall fun R =>
      ⟨truncateDomain B R (ψ : FockHilbert H),
        truncateDomain_mem_core B R (ψ : FockHilbert H), rfl⟩

theorem relative_truncate_graph_tendsto
    (B : ∀ n, H n →L[ℂ] H n)
    (V : (operator B).domain →ₗ[ℂ] FockHilbert H)
    (a b : ℝ)
    (hBound : ∀ x : (operator B).domain,
      ‖V x‖ ≤ a * ‖operator B x‖ + b * ‖(x : FockHilbert H)‖)
    (ψ : (operator B).domain) :
    Tendsto (fun R =>
      ((truncateDomain B R (ψ : FockHilbert H) : FockHilbert H),
        perturbed (operator B) V (truncateDomain B R (ψ : FockHilbert H))))
      atTop (𝓝 ((ψ : FockHilbert H), perturbed (operator B) V ψ)) := by
  exact (truncateDomain_tendsto B ψ).prodMk_nhds
    (relative_perturbed_tendsto (operator B) V a b hBound
      (fun R => truncateDomain B R (ψ : FockHilbert H)) ψ
      (truncateDomain_tendsto B ψ) (operator_truncateDomain_tendsto B ψ))

theorem closure_finiteCoreGraph_perturbed
    (B : ∀ n, H n →L[ℂ] H n)
    (V : (operator B).domain →ₗ[ℂ] FockHilbert H)
    (a b : ℝ)
    (hBound : ∀ x : (operator B).domain,
      ‖V x‖ ≤ a * ‖operator B x‖ + b * ‖(x : FockHilbert H)‖)
    (hClosed : (perturbed (operator B) V).IsClosed) :
    closure (finiteCoreGraph (perturbed (operator B) V)) =
      ((perturbed (operator B) V).graph :
        Set (FockHilbert H × FockHilbert H)) := by
  apply Set.Subset.antisymm
  · have hc : _root_.IsClosed
        ((perturbed (operator B) V).graph :
          Set (FockHilbert H × FockHilbert H)) := hClosed
    exact hc.closure_subset_iff.mpr (finiteCoreGraph_subset_graph _)
  · intro p hp
    obtain ⟨ψ, rfl⟩ :=
      (LinearPMap.mem_graph_iff' (perturbed (operator B) V)).mp hp
    apply mem_closure_of_tendsto (relative_truncate_graph_tendsto B V a b hBound ψ)
    exact Eventually.of_forall fun R =>
      ⟨truncateDomain B R (ψ : FockHilbert H),
        truncateDomain_mem_core B R (ψ : FockHilbert H), rfl⟩

end Sectors

section PhysicalField

local instance : NormedSpace ℂ Carrier := inferInstance

theorem freeEnergy_truncate_graph_tendsto {CE : ℝ} (hCE : 0 ≤ CE)
    (ψ : (freeEnergy hCE).domain) :
    Tendsto (fun R =>
      ((truncateDomain (energy hCE) R (ψ : Carrier) : Carrier),
        freeEnergy hCE (truncateDomain (energy hCE) R (ψ : Carrier))))
      atTop (𝓝 ((ψ : Carrier), freeEnergy hCE ψ)) :=
  truncate_graph_tendsto (energy hCE) ψ

theorem closure_finiteCoreGraph_freeEnergy {CE : ℝ} (hCE : 0 ≤ CE) :
    closure (finiteCoreGraph (freeEnergy hCE)) =
      ((freeEnergy hCE).graph : Set (Carrier × Carrier)) :=
  closure_finiteCoreGraph_operator (energy hCE) (energy_isSelfAdjoint hCE)

theorem sourceField_truncate_tendsto {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (ψ : (freeEnergy hCE).domain) :
    Tendsto (fun R => sourceFieldOnFree hCE z
      (truncateDomain (energy hCE) R (ψ : Carrier))) atTop
        (𝓝 (sourceFieldOnFree hCE z ψ)) := by
  apply relative_value_tendsto (freeEnergy hCE) (sourceFieldOnFree hCE z)
    1 (‖energy hCE 1 z‖ + ‖NativePhotonWeightedInsertion.sqrtOnePhoton hCE z‖ ^ 2)
    ?_ (fun R => truncateDomain (energy hCE) R (ψ : Carrier)) ψ
    (truncateDomain_tendsto (energy hCE) ψ)
    (operator_truncateDomain_tendsto (energy hCE) ψ)
  intro x
  simpa only [one_mul, div_one] using sourceField_norm_le hCE z x 1 zero_lt_one

theorem hamiltonian_truncate_tendsto {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : (freeEnergy hCE).domain) :
    Tendsto (fun R => hamiltonian hCE z q
      (truncateDomain (energy hCE) R (ψ : Carrier))) atTop
        (𝓝 (hamiltonian hCE z q ψ)) := by
  have hB := operator_truncateDomain_tendsto (energy hCE) ψ
  have hF := (sourceField_truncate_tendsto hCE z ψ).const_smul (q : ℂ)
  have hC := (truncateDomain_tendsto (energy hCE) ψ).const_smul
    (compensation hCE z q : ℂ)
  simpa only [hamiltonian_apply] using (hB.add hF).add hC

theorem hamiltonian_truncate_graph_tendsto {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) (ψ : (freeEnergy hCE).domain) :
    Tendsto (fun R =>
      ((truncateDomain (energy hCE) R (ψ : Carrier) : Carrier),
        hamiltonian hCE z q (truncateDomain (energy hCE) R (ψ : Carrier))))
      atTop (𝓝 ((ψ : Carrier), hamiltonian hCE z q ψ)) :=
  (truncateDomain_tendsto (energy hCE) ψ).prodMk_nhds
    (hamiltonian_truncate_tendsto hCE z q ψ)

theorem closure_finiteCoreGraph_hamiltonian {CE : ℝ} (hCE : 0 ≤ CE)
    (z : Sector 1) (q : ℝ) :
    closure (finiteCoreGraph (hamiltonian hCE z q)) =
      ((hamiltonian hCE z q).graph : Set (Carrier × Carrier)) := by
  apply Set.Subset.antisymm
  · have hClosed : _root_.IsClosed
        ((hamiltonian hCE z q).graph : Set (Carrier × Carrier)) :=
      (hamiltonian_isSelfAdjoint hCE z q).isClosed
    exact hClosed.closure_subset_iff.mpr (finiteCoreGraph_subset_graph _)
  · intro p hp
    obtain ⟨ψ, rfl⟩ := (LinearPMap.mem_graph_iff' (hamiltonian hCE z q)).mp hp
    apply mem_closure_of_tendsto (hamiltonian_truncate_graph_tendsto hCE z q ψ)
    exact Eventually.of_forall fun R =>
      ⟨truncateDomain (energy hCE) R (ψ : Carrier),
        truncateDomain_mem_core (energy hCE) R (ψ : Carrier), rfl⟩

end PhysicalField

end

end RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCore
