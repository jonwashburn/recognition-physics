import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.Module.WeakDual
import Mathlib.Topology.Order.OrderClosed

/-!
# A weak limit and a ground vector

The explicit overlap or anchor assumption prevents a weak limit
from vanishing. The conclusion depends on this extra information.
-/

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonWeakGround

open Filter LinearPMap
open scoped Topology InnerProductSpace

noncomputable section

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {α : Type*}

def WeakInnerTendsto (l : Filter α) (u : α → E) (x : E) : Prop :=
  ∀ v : E, Tendsto (fun n => inner ℂ v (u n)) l (𝓝 (inner ℂ v x))

omit [CompleteSpace E] in

theorem weakInnerTendsto_of_weakSpace
    {l : Filter α} {u : α → E} {x : E}
    (h : Tendsto (fun n => toWeakSpace ℂ E (u n)) l
      (𝓝 (toWeakSpace ℂ E x))) :
    WeakInnerTendsto l u x := by
  intro v
  have hc := WeakBilin.eval_continuous
    (topDualPairing ℂ E).flip (innerSL ℂ v)
  exact (hc.tendsto (toWeakSpace ℂ E x)).comp h

omit [CompleteSpace E] in

theorem weak_residual_pairing
    {l : Filter α} [l.NeBot]
    (A : E →ₗ.[ℂ] E) (hSym : A.IsFormalAdjoint A)
    (e : ℝ) (u : α → A.domain) (x : E)
    (hWeak : WeakInnerTendsto l (fun n => (u n : E)) x)
    (hResidual : Tendsto
      (fun n => ‖A (u n) - (e : ℂ) • (u n : E)‖) l (𝓝 0)) :
    ∀ v : A.domain,
      inner ℂ ((e : ℂ) • x) (v : E) = inner ℂ x (A v) := by
  have hStrong : Tendsto
      (fun n => A (u n) - (e : ℂ) • (u n : E)) l (𝓝 (0 : E)) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hResidual
  intro v
  have hZero : Tendsto
      (fun n => inner ℂ (v : E) (A (u n) - (e : ℂ) • (u n : E)))
      l (𝓝 (0 : ℂ)) := by
    simpa only [inner_zero_right] using
      (tendsto_const_nhds :
        Tendsto (fun _ : α => (v : E)) l (𝓝 (v : E))).inner
          (𝕜 := ℂ) hStrong
  have hFun :
      (fun n => inner ℂ (v : E) (A (u n) - (e : ℂ) • (u n : E))) =
      (fun n => inner ℂ (A v) (u n : E) -
        (e : ℂ) * inner ℂ (v : E) (u n : E)) := by
    funext n
    rw [inner_sub_right, inner_smul_right, ← hSym v (u n)]
  rw [hFun] at hZero
  have hLimit := (hWeak (A v)).sub ((hWeak (v : E)).const_mul (e : ℂ))
  have hCancel := tendsto_nhds_unique hLimit hZero
  have hPair : inner ℂ (A v) x = inner ℂ (v : E) ((e : ℂ) • x) := by
    rw [inner_smul_right]
    exact sub_eq_zero.mp hCancel
  have hConj := congrArg (starRingEnd ℂ) hPair
  simp only [inner_conj_symm] at hConj
  exact hConj.symm

theorem weak_approx_eigen_adjoint
    {l : Filter α} [l.NeBot]
    (A : E →ₗ.[ℂ] E) (hDense : Dense (A.domain : Set E))
    (hSym : A.IsFormalAdjoint A)
    (e : ℝ) (u : α → A.domain) (x : E)
    (hWeak : WeakInnerTendsto l (fun n => (u n : E)) x)
    (hResidual : Tendsto
      (fun n => ‖A (u n) - (e : ℂ) • (u n : E)‖) l (𝓝 0)) :
    ∃ hx : x ∈ A†.domain, A† ⟨x, hx⟩ = (e : ℂ) • x := by
  have hPair := weak_residual_pairing A hSym e u x hWeak hResidual
  have hx : x ∈ A†.domain :=
    LinearPMap.mem_adjoint_domain_of_exists x ⟨(e : ℂ) • x, hPair⟩
  exact ⟨hx, LinearPMap.adjoint_apply_eq hDense ⟨x, hx⟩ hPair⟩

theorem weak_approx_eigenvector
    {l : Filter α} [l.NeBot]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (e : ℝ) (u : α → A.domain) (x : E)
    (hWeak : WeakInnerTendsto l (fun n => (u n : E)) x)
    (hResidual : Tendsto
      (fun n => ‖A (u n) - (e : ℂ) • (u n : E)‖) l (𝓝 0)) :
    ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = (e : ℂ) • x := by
  have ha : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hSym : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    simpa only [ha] using h
  obtain ⟨hAdj, hValue⟩ :=
    weak_approx_eigen_adjoint A hA.dense_domain hSym e u x hWeak hResidual
  have hx : x ∈ A.domain := by
    simpa only [ha] using hAdj
  have hMap : A† ⟨x, hAdj⟩ = A ⟨x, hx⟩ :=
    (le_of_eq ha : A† ≤ A).2 rfl
  exact ⟨hx, hMap.symm.trans hValue⟩

omit [CompleteSpace E] in

theorem inner_overlap_eq_of_tendsto
    {l : Filter α} [l.NeBot] {u : α → E} {x : E}
    (hWeak : WeakInnerTendsto l u x) (v : E) (c : ℂ)
    (hOverlap : Tendsto (fun n => inner ℂ v (u n)) l (𝓝 c)) :
    inner ℂ v x = c :=
  tendsto_nhds_unique (hWeak v) hOverlap

omit [CompleteSpace E] in

theorem ne_zero_of_overlap_tendsto
    {l : Filter α} [l.NeBot] {u : α → E} {x : E}
    (hWeak : WeakInnerTendsto l u x) (v : E) (c : ℂ) (hc : c ≠ 0)
    (hOverlap : Tendsto (fun n => inner ℂ v (u n)) l (𝓝 c)) :
    x ≠ 0 := by
  intro hx
  apply hc
  have he := inner_overlap_eq_of_tendsto hWeak v c hOverlap
  simpa only [hx, inner_zero_right] using he.symm

omit [CompleteSpace E] in

theorem overlap_re_lower_bound
    {l : Filter α} [l.NeBot] {u : α → E} {x : E}
    (hWeak : WeakInnerTendsto l u x) (v : E) (δ : ℝ)
    (hBound : ∀ᶠ n in l, δ ≤ (inner ℂ v (u n)).re) :
    δ ≤ (inner ℂ v x).re := by
  have hLimit :=
    (Complex.continuous_re.tendsto (inner ℂ v x)).comp (hWeak v)
  exact ge_of_tendsto hLimit hBound

omit [CompleteSpace E] in

theorem ne_zero_of_overlap_re_lower_bound
    {l : Filter α} [l.NeBot] {u : α → E} {x : E}
    (hWeak : WeakInnerTendsto l u x) (v : E) (δ : ℝ) (hδ : 0 < δ)
    (hBound : ∀ᶠ n in l, δ ≤ (inner ℂ v (u n)).re) :
    x ≠ 0 := by
  have h := overlap_re_lower_bound hWeak v δ hBound
  intro hx
  have hδ0 : δ ≤ 0 := by simpa only [hx, inner_zero_right, Complex.zero_re] using h
  exact (not_le_of_gt hδ) hδ0

omit [CompleteSpace E] in

theorem overlap_norm_sq_lower_bound
    {l : Filter α} [l.NeBot] {u : α → E} {x : E}
    (hWeak : WeakInnerTendsto l u x) (v : E) (δ : ℝ)
    (hBound : ∀ᶠ n in l, δ ≤ ‖inner ℂ v (u n)‖ ^ 2) :
    δ ≤ ‖inner ℂ v x‖ ^ 2 := by
  exact ge_of_tendsto ((hWeak v).norm.pow 2) hBound

omit [CompleteSpace E] in

theorem ne_zero_of_overlap_norm_sq_lower_bound
    {l : Filter α} [l.NeBot] {u : α → E} {x : E}
    (hWeak : WeakInnerTendsto l u x) (v : E) (δ : ℝ) (hδ : 0 < δ)
    (hBound : ∀ᶠ n in l, δ ≤ ‖inner ℂ v (u n)‖ ^ 2) :
    x ≠ 0 := by
  have h := overlap_norm_sq_lower_bound hWeak v δ hBound
  intro hx
  have hδ0 : δ ≤ 0 := by simpa only [hx, inner_zero_right, norm_zero, zero_pow (by decide : 2 ≠ 0)] using h
  exact (not_le_of_gt hδ) hδ0

theorem nonzero_weak_approx_eigenvector_of_overlap
    {l : Filter α} [l.NeBot]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (e : ℝ) (u : α → A.domain) (x : E)
    (hWeak : WeakInnerTendsto l (fun n => (u n : E)) x)
    (hResidual : Tendsto
      (fun n => ‖A (u n) - (e : ℂ) • (u n : E)‖) l (𝓝 0))
    (v : E) (c : ℂ) (hc : c ≠ 0)
    (hOverlap : Tendsto (fun n => inner ℂ v (u n : E)) l (𝓝 c)) :
    ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = (e : ℂ) • x ∧ x ≠ 0 := by
  obtain ⟨hx, hValue⟩ := weak_approx_eigenvector A hA e u x hWeak hResidual
  exact ⟨hx, hValue, ne_zero_of_overlap_tendsto hWeak v c hc hOverlap⟩

theorem nonzero_weak_approx_eigenvector_of_anchor
    {l : Filter α} [l.NeBot]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (e : ℝ) (u : α → A.domain) (x : E)
    (hWeak : WeakInnerTendsto l (fun n => (u n : E)) x)
    (hResidual : Tendsto
      (fun n => ‖A (u n) - (e : ℂ) • (u n : E)‖) l (𝓝 0))
    (v : E) (δ : ℝ) (hδ : 0 < δ)
    (hAnchor : ∀ᶠ n in l, δ ≤ ‖inner ℂ v (u n : E)‖ ^ 2) :
    ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = (e : ℂ) • x ∧ x ≠ 0 := by
  obtain ⟨hx, hValue⟩ := weak_approx_eigenvector A hA e u x hWeak hResidual
  exact ⟨hx, hValue,
    ne_zero_of_overlap_norm_sq_lower_bound hWeak v δ hδ hAnchor⟩

end

end RecognitionPhysics.Derivation.Foundation.NativePhotonWeakGround
