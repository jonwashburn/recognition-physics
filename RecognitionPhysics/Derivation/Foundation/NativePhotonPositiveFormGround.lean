import RecognitionPhysics.Derivation.Foundation.NativePhotonWeakExtraction
import Mathlib.Data.Real.Sqrt

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveFormGround

open Filter TopologicalSpace LinearPMap NativePhotonWeakGround NativePhotonWeakExtraction
open scoped Topology InnerProductSpace

noncomputable section

variable {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def positiveFormCore (A : E →ₗ.[ℂ] E) (hSym : A.IsFormalAdjoint A)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : E) (A u)).re) :
    PreInnerProductSpace.Core ℂ A.domain where
  inner x y := inner ℂ (x : E) (A y)
  conj_inner_symm x y := by
    rw [inner_conj_symm]
    exact hSym x y
  re_inner_nonneg := hPos
  add_left x y z := by
    exact inner_add_left (x : E) (y : E) (A z)
  smul_left x y c := by
    exact inner_smul_left (𝕜 := ℂ) (r := c) (x : E) (A y)

omit [CompleteSpace E] in

theorem positive_form_cauchy_schwarz
    (A : E →ₗ.[ℂ] E) (hSym : A.IsFormalAdjoint A)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : E) (A u)).re)
    (x y : A.domain) :
    ‖inner ℂ (A x) (y : E)‖ ^ 2 ≤
      (inner ℂ (x : E) (A x)).re * (inner ℂ (y : E) (A y)).re := by
  letI := positiveFormCore A hSym hPos
  have h := InnerProductSpace.Core.inner_mul_inner_self_le (𝕜 := ℂ) x y
  change ‖inner ℂ (x : E) (A y)‖ * ‖inner ℂ (y : E) (A x)‖ ≤
    (inner ℂ (x : E) (A x)).re * (inner ℂ (y : E) (A y)).re at h
  simpa only [← hSym x y, norm_inner_symm (y : E) (A x), pow_two] using h

omit [CompleteSpace E] in

theorem positive_form_tests_tendsto_zero
    {α : Type*} {l : Filter α}
    (A : E →ₗ.[ℂ] E) (hSym : A.IsFormalAdjoint A)
    (hPos : ∀ u : A.domain, 0 ≤ (inner ℂ (u : E) (A u)).re)
    (u : α → A.domain)
    (hEnergy : Tendsto (fun n => (inner ℂ (u n : E) (A (u n))).re) l (𝓝 0))
    (v : A.domain) :
    Tendsto (fun n => inner ℂ (A v) (u n : E)) l (𝓝 0) := by
  have hSq : Tendsto (fun n => ‖inner ℂ (A v) (u n : E)‖ ^ 2) l (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _)
      (fun n => positive_form_cauchy_schwarz A hSym hPos v (u n))
    simpa only [mul_zero] using hEnergy.const_mul (inner ℂ (v : E) (A v)).re
  have hNorm : Tendsto (fun n => ‖inner ℂ (A v) (u n : E)‖) l (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hSq.sqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hNorm

def energyShift (A : E →ₗ.[ℂ] E) (e : ℝ) : E →ₗ.[ℂ] E :=
  ⟨A.domain, A.toFun - (e : ℂ) • A.domain.subtype⟩

omit [CompleteSpace E] in
@[simp] theorem energyShift_apply (A : E →ₗ.[ℂ] E) (e : ℝ) (u : A.domain) :
    energyShift A e u = A u - (e : ℂ) • (u : E) := rfl

omit [CompleteSpace E] in
theorem energyShift_formal (A : E →ₗ.[ℂ] E)
    (hSym : A.IsFormalAdjoint A) (e : ℝ) :
    (energyShift A e).IsFormalAdjoint (energyShift A e) := by
  intro u v
  simp only [energyShift_apply, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, Complex.conj_ofReal, hSym u v]

theorem weak_minimizing_eigenvector
    {α : Type*} {l : Filter α} [l.NeBot]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (e : ℝ)
    (hFloor : ∀ v : A.domain,
      0 ≤ (inner ℂ (v : E) (A v - (e : ℂ) • (v : E))).re)
    (u : α → A.domain) (x : E)
    (hWeak : WeakInnerTendsto l (fun n => (u n : E)) x)
    (hEnergy : Tendsto
      (fun n => (inner ℂ (u n : E) (A (u n) - (e : ℂ) • (u n : E))).re)
      l (𝓝 0)) :
    ∃ hx : x ∈ A.domain, A ⟨x, hx⟩ = (e : ℂ) • x := by
  have ha : A† = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hSym : A.IsFormalAdjoint A := by
    simpa only [ha] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  have hPair : ∀ v : A.domain,
      inner ℂ ((e : ℂ) • x) (v : E) = inner ℂ x (A v) := by
    intro v
    have hTest := positive_form_tests_tendsto_zero (energyShift A e)
      (energyShift_formal A hSym e) hFloor u hEnergy v
    have hZero : inner ℂ (energyShift A e v) x = 0 :=
      tendsto_nhds_unique (hWeak (energyShift A e v)) hTest
    have hc := congrArg (starRingEnd ℂ) hZero
    simp only [inner_conj_symm, _root_.map_zero, energyShift_apply,
      inner_sub_right, inner_smul_right] at hc
    rw [inner_smul_left, Complex.conj_ofReal]
    exact (sub_eq_zero.mp hc).symm
  have hxAdj := LinearPMap.mem_adjoint_domain_of_exists x ⟨(e : ℂ) • x, hPair⟩
  have hValue := LinearPMap.adjoint_apply_eq hA.dense_domain ⟨x, hxAdj⟩ hPair
  have hx : x ∈ A.domain := by simpa only [ha] using hxAdj
  have hMap : A† ⟨x, hxAdj⟩ = A ⟨x, hx⟩ :=
    (le_of_eq ha : A† ≤ A).2 rfl
  exact ⟨hx, hMap.symm.trans hValue⟩

theorem exists_nonzero_eigenvector_of_minimizing_anchor [SeparableSpace E]
    (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (e : ℝ)
    (hFloor : ∀ v : A.domain,
      0 ≤ (inner ℂ (v : E) (A v - (e : ℂ) • (v : E))).re)
    (u : ℕ → A.domain) (R : ℝ) (hBound : ∀ n, ‖(u n : E)‖ ≤ R)
    (hEnergy : Tendsto
      (fun n => (inner ℂ (u n : E) (A (u n) - (e : ℂ) • (u n : E))).re)
      atTop (𝓝 0))
    (v : E) (δ : ℝ) (hδ : 0 < δ)
    (hAnchor : ∀ᶠ n in atTop, δ ≤ ‖inner ℂ v (u n : E)‖ ^ 2) :
    ∃ x : E, x ≠ 0 ∧ ∃ hx : x ∈ A.domain,
      A ⟨x, hx⟩ = (e : ℂ) • x := by
  obtain ⟨x, _, σ, hσ, hWeak⟩ :=
    exists_weakInner_subsequence (fun n => (u n : E)) R hBound
  obtain ⟨hx, hv⟩ := weak_minimizing_eigenvector A hA e hFloor
    (fun n => u (σ n)) x hWeak (hEnergy.comp hσ.tendsto_atTop)
  exact ⟨x, ne_zero_of_overlap_norm_sq_lower_bound hWeak v δ hδ
    (hσ.tendsto_atTop.eventually hAnchor), hx, hv⟩

end

end RecognitionPhysics.Derivation.Foundation.NativePhotonPositiveFormGround
