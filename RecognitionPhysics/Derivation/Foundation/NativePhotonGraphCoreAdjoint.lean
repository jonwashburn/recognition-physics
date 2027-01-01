import RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCore
import Mathlib.Analysis.InnerProductSpace.Continuous

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCoreAdjoint

open Filter LinearPMap RecognitionPhysics.Foundation.NativePhotonSectorOperator NativePhotonGraphCore
open NativePhotonPhysicalField NativePhotonSourceHamiltonian
open scoped Topology InnerProductSpace

noncomputable section

section Generic

variable {E F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {α : Type*}

theorem pairing_of_graph_tendsto
    (T : E →ₗ.[ℂ] F) {l : Filter α} [l.NeBot]
    (u : α → T.domain) (x : T.domain) (y : F) (w : E)
    (hu : Tendsto (fun n => (u n : E)) l (𝓝 (x : E)))
    (hTu : Tendsto (fun n => T (u n)) l (𝓝 (T x)))
    (hPair : ∀ᶠ n in l, inner ℂ w (u n : E) = inner ℂ y (T (u n))) :
    inner ℂ w (x : E) = inner ℂ y (T x) := by
  have hLeft : Tendsto (fun n => inner ℂ w (u n : E)) l
      (𝓝 (inner ℂ w (x : E))) :=
    (tendsto_const_nhds :
      Tendsto (fun _ : α => w) l (𝓝 w)).inner (𝕜 := ℂ) hu
  have hRight : Tendsto (fun n => inner ℂ y (T (u n))) l
      (𝓝 (inner ℂ y (T x))) :=
    (tendsto_const_nhds :
      Tendsto (fun _ : α => y) l (𝓝 y)).inner (𝕜 := ℂ) hTu
  exact tendsto_nhds_unique (Filter.Tendsto.congr' hPair hLeft) hRight

theorem pairing_of_core_approximations
    (T : E →ₗ.[ℂ] F) (C : Submodule ℂ E)
    (approx : T.domain → ℕ → T.domain)
    (hCore : ∀ x n, (approx x n : E) ∈ C)
    (hApprox : ∀ x, Tendsto (fun n => (approx x n : E)) atTop (𝓝 (x : E)))
    (hImage : ∀ x, Tendsto (fun n => T (approx x n)) atTop (𝓝 (T x)))
    (y : F) (w : E)
    (hTest : ∀ x : T.domain, (x : E) ∈ C →
      inner ℂ w (x : E) = inner ℂ y (T x)) :
    ∀ x : T.domain, inner ℂ w (x : E) = inner ℂ y (T x) := by
  intro x
  exact pairing_of_graph_tendsto T (approx x) x y w
    (hApprox x) (hImage x)
    (Eventually.of_forall fun n => hTest (approx x n) (hCore x n))

theorem mem_adjoint_of_core_approximations
    (T : E →ₗ.[ℂ] F) (C : Submodule ℂ E)
    (approx : T.domain → ℕ → T.domain)
    (hCore : ∀ x n, (approx x n : E) ∈ C)
    (hApprox : ∀ x, Tendsto (fun n => (approx x n : E)) atTop (𝓝 (x : E)))
    (hImage : ∀ x, Tendsto (fun n => T (approx x n)) atTop (𝓝 (T x)))
    (y : F) (w : E)
    (hTest : ∀ x : T.domain, (x : E) ∈ C →
      inner ℂ w (x : E) = inner ℂ y (T x)) :
    y ∈ T†.domain := by
  exact LinearPMap.mem_adjoint_domain_of_exists y
    ⟨w, pairing_of_core_approximations T C approx hCore hApprox hImage y w hTest⟩

theorem adjoint_of_core_approximations
    (T : E →ₗ.[ℂ] F) (hDense : Dense (T.domain : Set E))
    (C : Submodule ℂ E)
    (approx : T.domain → ℕ → T.domain)
    (hCore : ∀ x n, (approx x n : E) ∈ C)
    (hApprox : ∀ x, Tendsto (fun n => (approx x n : E)) atTop (𝓝 (x : E)))
    (hImage : ∀ x, Tendsto (fun n => T (approx x n)) atTop (𝓝 (T x)))
    (y : F) (w : E)
    (hTest : ∀ x : T.domain, (x : E) ∈ C →
      inner ℂ w (x : E) = inner ℂ y (T x)) :
    ∃ hy : y ∈ T†.domain, T† ⟨y, hy⟩ = w := by
  have hPair := pairing_of_core_approximations
    T C approx hCore hApprox hImage y w hTest
  have hy : y ∈ T†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists y ⟨w, hPair⟩
  exact ⟨hy, LinearPMap.adjoint_apply_eq hDense ⟨y, hy⟩ hPair⟩

theorem selfAdjoint_value_of_pairing
    (T : E →ₗ.[ℂ] E) (hT : IsSelfAdjoint T) (y w : E)
    (hPair : ∀ x : T.domain, inner ℂ w (x : E) = inner ℂ y (T x)) :
    ∃ hy : y ∈ T.domain, T ⟨y, hy⟩ = w := by
  have hAdj : y ∈ T†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists y ⟨w, hPair⟩
  have hValue : T† ⟨y, hAdj⟩ = w :=
    LinearPMap.adjoint_apply_eq hT.dense_domain ⟨y, hAdj⟩ hPair
  have ht : T† = T := LinearPMap.isSelfAdjoint_def.mp hT
  have hy : y ∈ T.domain := by simpa only [ht] using hAdj
  have hMap : T† ⟨y, hAdj⟩ = T ⟨y, hy⟩ :=
    (le_of_eq ht : T† ≤ T).2 rfl
  exact ⟨hy, hMap.symm.trans hValue⟩

theorem selfAdjoint_value_of_core_approximations
    (T : E →ₗ.[ℂ] E) (hT : IsSelfAdjoint T) (C : Submodule ℂ E)
    (approx : T.domain → ℕ → T.domain)
    (hCore : ∀ x n, (approx x n : E) ∈ C)
    (hApprox : ∀ x, Tendsto (fun n => (approx x n : E)) atTop (𝓝 (x : E)))
    (hImage : ∀ x, Tendsto (fun n => T (approx x n)) atTop (𝓝 (T x)))
    (y w : E)
    (hTest : ∀ x : T.domain, (x : E) ∈ C →
      inner ℂ w (x : E) = inner ℂ y (T x)) :
    ∃ hy : y ∈ T.domain, T ⟨y, hy⟩ = w :=
  selfAdjoint_value_of_pairing T hT y w
    (pairing_of_core_approximations T C approx hCore hApprox hImage y w hTest)

theorem selfAdjoint_shifted_value_of_core_approximations
    (T : E →ₗ.[ℂ] E) (hT : IsSelfAdjoint T) (C : Submodule ℂ E)
    (approx : T.domain → ℕ → T.domain)
    (hCore : ∀ x n, (approx x n : E) ∈ C)
    (hApprox : ∀ x, Tendsto (fun n => (approx x n : E)) atTop (𝓝 (x : E)))
    (hImage : ∀ x, Tendsto (fun n => T (approx x n)) atTop (𝓝 (T x)))
    (s : ℝ) (y w : E)
    (hTest : ∀ x : T.domain, (x : E) ∈ C →
      inner ℂ (T x + (s : ℂ) • (x : E)) y = inner ℂ (x : E) w) :
    ∃ hy : y ∈ T.domain, T ⟨y, hy⟩ + (s : ℂ) • y = w := by
  have hPair : ∀ x : T.domain, (x : E) ∈ C →
      inner ℂ (w - (s : ℂ) • y) (x : E) = inner ℂ y (T x) := by
    intro x hx
    have h := hTest x hx
    rw [inner_add_left, inner_smul_left, Complex.conj_ofReal] at h
    have h' : inner ℂ (T x) y = inner ℂ (x : E) (w - (s : ℂ) • y) := by
      rw [inner_sub_right, inner_smul_right]
      exact (eq_sub_iff_add_eq).mpr h
    have hc := congrArg (starRingEnd ℂ) h'
    simp only [inner_conj_symm] at hc
    exact hc.symm
  obtain ⟨hy, hValue⟩ := selfAdjoint_value_of_core_approximations
    T hT C approx hCore hApprox hImage y (w - (s : ℂ) • y) hPair
  exact ⟨hy, by rw [hValue, sub_add_cancel]⟩

end Generic

section ActualSourceHamiltonian

local instance : NormedSpace ℂ Carrier := inferInstance

theorem hamiltonian_pairing_of_finite_core
    {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) (y w : Carrier)
    (hTest : ∀ x : (hamiltonian hCE z q).domain,
      (x : Carrier) ∈ finiteSectorCore (H := Sector) →
        inner ℂ w (x : Carrier) = inner ℂ y (hamiltonian hCE z q x)) :
    ∀ x : (hamiltonian hCE z q).domain,
      inner ℂ w (x : Carrier) = inner ℂ y (hamiltonian hCE z q x) := by
  apply pairing_of_core_approximations (hamiltonian hCE z q)
    (finiteSectorCore (H := Sector))
    (fun x R => truncateDomain (energy hCE) R (x : Carrier))
    (fun x R => truncateDomain_mem_core (energy hCE) R (x : Carrier))
    (fun x => truncateDomain_tendsto (energy hCE) x)
    (fun x => hamiltonian_truncate_tendsto hCE z q x) y w hTest

theorem hamiltonian_adjoint_of_finite_core
    {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) (y w : Carrier)
    (hTest : ∀ x : (hamiltonian hCE z q).domain,
      (x : Carrier) ∈ finiteSectorCore (H := Sector) →
        inner ℂ w (x : Carrier) = inner ℂ y (hamiltonian hCE z q x)) :
    ∃ hy : y ∈ (hamiltonian hCE z q)†.domain,
      (hamiltonian hCE z q)† ⟨y, hy⟩ = w := by
  have hPair := hamiltonian_pairing_of_finite_core hCE z q y w hTest
  have hy : y ∈ (hamiltonian hCE z q)†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists y ⟨w, hPair⟩
  exact ⟨hy, LinearPMap.adjoint_apply_eq
    (hamiltonian_denseDomain hCE z q) ⟨y, hy⟩ hPair⟩

theorem hamiltonian_value_of_finite_core
    {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q : ℝ) (y w : Carrier)
    (hTest : ∀ x : (hamiltonian hCE z q).domain,
      (x : Carrier) ∈ finiteSectorCore (H := Sector) →
        inner ℂ w (x : Carrier) = inner ℂ y (hamiltonian hCE z q x)) :
    ∃ hy : y ∈ (hamiltonian hCE z q).domain,
      hamiltonian hCE z q ⟨y, hy⟩ = w :=
  selfAdjoint_value_of_pairing (hamiltonian hCE z q)
    (hamiltonian_isSelfAdjoint hCE z q) y w
    (hamiltonian_pairing_of_finite_core hCE z q y w hTest)

theorem hamiltonian_shifted_value_of_finite_core
    {CE : ℝ} (hCE : 0 ≤ CE) (z : Sector 1) (q s : ℝ) (y w : Carrier)
    (hTest : ∀ x : (hamiltonian hCE z q).domain,
      (x : Carrier) ∈ finiteSectorCore (H := Sector) →
        inner ℂ (hamiltonian hCE z q x + (s : ℂ) • (x : Carrier)) y =
          inner ℂ (x : Carrier) w) :
    ∃ hy : y ∈ (hamiltonian hCE z q).domain,
      hamiltonian hCE z q ⟨y, hy⟩ + (s : ℂ) • y = w := by
  exact selfAdjoint_shifted_value_of_core_approximations
    (hamiltonian hCE z q) (hamiltonian_isSelfAdjoint hCE z q)
    (finiteSectorCore (H := Sector))
    (fun x R => truncateDomain (energy hCE) R (x : Carrier))
    (fun x R => truncateDomain_mem_core (energy hCE) R (x : Carrier))
    (fun x => truncateDomain_tendsto (energy hCE) x)
    (fun x => hamiltonian_truncate_tendsto hCE z q x) s y w hTest

end ActualSourceHamiltonian

end

end RecognitionPhysics.Derivation.Foundation.NativePhotonGraphCoreAdjoint
