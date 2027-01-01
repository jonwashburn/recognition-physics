import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeGround
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteNativeGround

open Filter LinearPMap RecognitionPhysics.Foundation.NativePhotonSectorOperator
open NativePhotonFiniteSectorCompactness NativePhotonFiniteModeGround
open scoped Topology InnerProductSpace BigOperators

noncomputable section

variable {κ : Type*} [Fintype κ]
variable {H : ℕ → Type*}
variable [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℂ (H n)]
variable [∀ n, CompleteSpace (H n)] [∀ n, FiniteDimensional ℂ (H n)]

abbrev NativeFock (κ : Type*) (H : ℕ → Type*)
    [∀ n, NormedAddCommGroup (H n)] := PiLp 2 (fun _ : κ => FockHilbert H)

theorem exists_strong_subsequence_of_component_moments
    (u : ℕ → NativeFock κ H) (A M : ℝ)
    (hA : ∀ j, ‖u j‖ ≤ A)
    (hM : ∀ j k, MomentBound (u j k) M) :
    ∃ x : NativeFock κ H, ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 x) := by
  let S : Set (κ → FockHilbert H) :=
    Set.pi Set.univ (fun _ => momentBall (H := H) A M)
  have hS : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_momentBall A M
  let e := PiLp.homeomorph 2 (fun _ : κ => FockHilbert H)
  have hK : IsCompact (e.symm '' S) := hS.image e.symm.continuous
  have hu : ∀ j, u j ∈ e.symm '' S := by
    intro j
    refine ⟨e (u j), ?_, e.symm_apply_apply (u j)⟩
    intro k hk
    exact ⟨(PiLp.norm_apply_le (u j) k).trans (hA j), hM j k⟩
  obtain ⟨x, _, σ, hσ, ht⟩ := hK.tendsto_subseq hu
  exact ⟨x, σ, hσ, ht⟩

theorem exists_normalized_strong_subsequence
    (u : ℕ → NativeFock κ H) (M : ℝ)
    (hunit : ∀ j, ‖u j‖ = 1)
    (hM : ∀ j k, MomentBound (u j k) M) :
    ∃ x : NativeFock κ H, ‖x‖ = 1 ∧ ∃ σ : ℕ → ℕ,
      StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 x) := by
  obtain ⟨x, σ, hσ, ht⟩ :=
    exists_strong_subsequence_of_component_moments u 1 M
      (fun j => (hunit j).le) hM
  have hx : ‖x‖ = 1 := by
    have hn := ht.norm
    simp only [Function.comp_apply, hunit] at hn
    exact tendsto_nhds_unique hn tendsto_const_nhds
  exact ⟨x, hx, σ, hσ, ht⟩

theorem exists_normalized_ground_of_component_coercivity
    (A : NativeFock κ H →ₗ.[ℂ] NativeFock κ H) (hA : IsSelfAdjoint A)
    (w : A.domain) (hw : ‖(w : NativeFock κ H)‖ = 1)
    (L b μ : ℝ) (hμ : 0 < μ)
    (hL : ∀ v : A.domain, ‖(v : NativeFock κ H)‖ = 1 → L ≤ formEnergy A v)
    (hCoercive : ∀ v : A.domain, ‖(v : NativeFock κ H)‖ = 1 →
      ∀ k (s : Finset ℕ),
        μ * (∑ n ∈ s, (n : ℝ) * ‖(v : NativeFock κ H) k n‖ ^ 2) ≤
          formEnergy A v + b) :
    ∃ x : NativeFock κ H, ‖x‖ = 1 ∧ ∃ hx : x ∈ A.domain,
      A ⟨x, hx⟩ = (groundEnergy A : ℂ) • x ∧
      formEnergy A ⟨x, hx⟩ = groundEnergy A ∧
      (∀ v : A.domain, ‖(v : NativeFock κ H)‖ = 1 →
        formEnergy A ⟨x, hx⟩ ≤ formEnergy A v) := by
  obtain ⟨u, hu, _, _, hupper, ht⟩ :=
    exists_normalized_minimizing_sequence A w hw L hL
  let M := (groundEnergy A + 1 + b) / μ
  have hM : ∀ j k, MomentBound ((u j : NativeFock κ H) k) M := by
    intro j k s
    apply (le_div_iff₀ hμ).2
    have hc := hCoercive (u j) (hu j) k s
    have he := hupper j
    nlinarith
  obtain ⟨x, hxnorm, σ, hσ, hStrong⟩ :=
    exists_normalized_strong_subsequence (fun j => (u j : NativeFock κ H)) M hu hM
  have hWeak : NativePhotonWeakGround.WeakInnerTendsto atTop
      (fun j => (u (σ j) : NativeFock κ H)) x := by
    intro v
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => v) atTop (𝓝 v)).inner
      (𝕜 := ℂ) hStrong
  have hFloor := shifted_form_nonneg_of_normalized_floor A (groundEnergy A)
    (fun v hv => groundEnergy_le A L hL v hv)
  have hz : Tendsto (fun j =>
      (inner ℂ (u j : NativeFock κ H)
        (A (u j) - (groundEnergy A : ℂ) • (u j : NativeFock κ H))).re)
      atTop (𝓝 0) := by
    simpa only [shifted_form_eq, hu, one_pow, mul_one, sub_self] using
      ht.sub_const (groundEnergy A)
  obtain ⟨hx, hxeig⟩ := NativePhotonPositiveFormGround.weak_minimizing_eigenvector
    A hA (groundEnergy A) hFloor (fun j => u (σ j)) x hWeak
      (hz.comp hσ.tendsto_atTop)
  have hxenergy : formEnergy A ⟨x, hx⟩ = groundEnergy A := by
    simp only [formEnergy, hxeig, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re, hxnorm, one_pow, mul_one]
  refine ⟨x, hxnorm, hx, hxeig, hxenergy, ?_⟩
  intro v hv
  rw [hxenergy]
  exact groundEnergy_le A L hL v hv

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteNativeGround
