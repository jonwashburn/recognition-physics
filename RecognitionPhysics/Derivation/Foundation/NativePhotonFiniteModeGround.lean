import RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteSectorCompactness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# A ground state under a coercivity condition

The argument needs control of the number moment. The assumptions
in the theorem specify the compactness and energy information used.
-/

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeGround

open Filter LinearPMap RecognitionPhysics.Foundation.NativePhotonSectorOperator NativePhotonFiniteSectorCompactness
open scoped Topology InnerProductSpace BigOperators

noncomputable section

section Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def formEnergy (A : E →ₗ.[ℂ] E) (u : A.domain) : ℝ :=
  (inner ℂ (u : E) (A u)).re

def normalizedEnergies (A : E →ₗ.[ℂ] E) : Set ℝ :=
  {a | ∃ u : A.domain, ‖(u : E)‖ = 1 ∧ formEnergy A u = a}

def groundEnergy (A : E →ₗ.[ℂ] E) : ℝ := sInf (normalizedEnergies A)

theorem normalizedEnergies_nonempty (A : E →ₗ.[ℂ] E)
    (w : A.domain) (hw : ‖(w : E)‖ = 1) :
    (normalizedEnergies A).Nonempty :=
  ⟨formEnergy A w, w, hw, rfl⟩

theorem normalizedEnergies_bddBelow (A : E →ₗ.[ℂ] E) (L : ℝ)
    (hL : ∀ u : A.domain, ‖(u : E)‖ = 1 → L ≤ formEnergy A u) :
    BddBelow (normalizedEnergies A) := by
  refine ⟨L, ?_⟩
  rintro a ⟨u, hu, rfl⟩
  exact hL u hu

theorem groundEnergy_le (A : E →ₗ.[ℂ] E) (L : ℝ)
    (hL : ∀ u : A.domain, ‖(u : E)‖ = 1 → L ≤ formEnergy A u)
    (u : A.domain) (hu : ‖(u : E)‖ = 1) :
    groundEnergy A ≤ formEnergy A u :=
  csInf_le (normalizedEnergies_bddBelow A L hL) ⟨u, hu, rfl⟩

theorem le_groundEnergy (A : E →ₗ.[ℂ] E)
    (w : A.domain) (hw : ‖(w : E)‖ = 1) (L : ℝ)
    (hL : ∀ u : A.domain, ‖(u : E)‖ = 1 → L ≤ formEnergy A u) :
    L ≤ groundEnergy A := by
  apply le_csInf (normalizedEnergies_nonempty A w hw)
  rintro a ⟨u, hu, rfl⟩
  exact hL u hu

theorem formEnergy_real_smul (A : E →ₗ.[ℂ] E) (r : ℝ) (v : A.domain) :
    formEnergy A ((r : ℂ) • v) = r ^ 2 * formEnergy A v := by
  unfold formEnergy
  rw [LinearPMap.map_smul]
  change (inner ℂ ((r : ℂ) • (v : E)) ((r : ℂ) • A v)).re = _
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero]
  ring

theorem shifted_form_eq (A : E →ₗ.[ℂ] E) (e : ℝ) (v : A.domain) :
    (inner ℂ (v : E) (A v - (e : ℂ) • (v : E))).re =
      formEnergy A v - e * ‖(v : E)‖ ^ 2 := by
  simp only [formEnergy, inner_sub_right, inner_smul_right, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]

theorem shifted_form_nonneg_of_normalized_floor
    (A : E →ₗ.[ℂ] E) (e : ℝ)
    (hFloor : ∀ u : A.domain, ‖(u : E)‖ = 1 → e ≤ formEnergy A u) :
    ∀ v : A.domain,
      0 ≤ (inner ℂ (v : E) (A v - (e : ℂ) • (v : E))).re := by
  intro v
  by_cases hv : (v : E) = 0
  · simp [hv]
  · have hn : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : A.domain := ((‖(v : E)‖⁻¹ : ℝ) : ℂ) • v
    have hu : ‖(u : E)‖ = 1 := by
      change ‖((‖(v : E)‖⁻¹ : ℝ) : ℂ) • (v : E)‖ = 1
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
    have hrec : (‖(v : E)‖ : ℂ) • u = v := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hscale : formEnergy A v = ‖(v : E)‖ ^ 2 * formEnergy A u := by
      simpa only [hrec] using formEnergy_real_smul A ‖(v : E)‖ u
    have hle := mul_le_mul_of_nonneg_left (hFloor u hu) (sq_nonneg ‖(v : E)‖)
    rw [shifted_form_eq, hscale]
    nlinarith

theorem exists_normalized_minimizing_sequence
    (A : E →ₗ.[ℂ] E) (w : A.domain) (hw : ‖(w : E)‖ = 1) (L : ℝ)
    (hL : ∀ u : A.domain, ‖(u : E)‖ = 1 → L ≤ formEnergy A u) :
    ∃ u : ℕ → A.domain,
      (∀ n, ‖(u n : E)‖ = 1) ∧
      (∀ n, groundEnergy A ≤ formEnergy A (u n)) ∧
      (∀ n, formEnergy A (u n) < groundEnergy A + 1 / ((n : ℝ) + 1)) ∧
      (∀ n, formEnergy A (u n) ≤ groundEnergy A + 1) ∧
      Tendsto (fun n => formEnergy A (u n)) atTop (𝓝 (groundEnergy A)) := by
  classical
  have hex : ∀ n : ℕ, ∃ u : A.domain, ‖(u : E)‖ = 1 ∧
      formEnergy A u < groundEnergy A + 1 / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨a, ⟨u, hu, hau⟩, ha⟩ :=
      exists_lt_of_csInf_lt (normalizedEnergies_nonempty A w hw)
        (show groundEnergy A < groundEnergy A + 1 / ((n : ℝ) + 1) by linarith)
    exact ⟨u, hu, hau.symm ▸ ha⟩
  choose u hu hclose using hex
  have hlo : ∀ n, groundEnergy A ≤ formEnergy A (u n) :=
    fun n => groundEnergy_le A L hL (u n) (hu n)
  have hupper : ∀ n, formEnergy A (u n) ≤ groundEnergy A + 1 := by
    intro n
    have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have heps : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      exact (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2 hden
    linarith [hclose n]
  have hzero : Tendsto (fun n => formEnergy A (u n) - groundEnergy A)
      atTop (𝓝 0) := by
    apply squeeze_zero (g := fun n : ℕ => 1 / ((n : ℝ) + 1))
      (fun n => sub_nonneg.mpr (hlo n))
      (fun n => by linarith [hclose n])
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, hu, hlo, hclose, hupper, ?_⟩
  simpa only [sub_add_cancel, zero_add] using hzero.add_const (groundEnergy A)

end Variational

section Fock

variable {H : ℕ → Type*}
variable [∀ n, NormedAddCommGroup (H n)]
variable [∀ n, InnerProductSpace ℂ (H n)] [∀ n, CompleteSpace (H n)]
variable [∀ n, FiniteDimensional ℂ (H n)]

theorem exists_minimizing_sequence_of_number_coercivity
    (A : FockHilbert H →ₗ.[ℂ] FockHilbert H)
    (w : A.domain) (hw : ‖(w : FockHilbert H)‖ = 1) (L b μ : ℝ) (hμ : 0 < μ)
    (hL : ∀ u : A.domain, ‖(u : FockHilbert H)‖ = 1 → L ≤ formEnergy A u)
    (hCoercive : ∀ u : A.domain, ‖(u : FockHilbert H)‖ = 1 →
      ∀ s : Finset ℕ,
        μ * (∑ n ∈ s, (n : ℝ) * ‖(u : FockHilbert H) n‖ ^ 2) ≤
          formEnergy A u + b) :
    ∃ u : ℕ → A.domain,
      (∀ j, ‖(u j : FockHilbert H)‖ = 1) ∧
      (∀ j, MomentBound (u j : FockHilbert H) ((groundEnergy A + 1 + b) / μ)) ∧
      Tendsto (fun j => formEnergy A (u j)) atTop (𝓝 (groundEnergy A)) := by
  obtain ⟨u, hu, _, _, hupper, ht⟩ :=
    exists_normalized_minimizing_sequence A w hw L hL
  refine ⟨u, hu, ?_, ht⟩
  intro j s
  apply (le_div_iff₀ hμ).2
  have hc := hCoercive (u j) (hu j) s
  nlinarith [hupper j]

theorem exists_normalized_ground_of_number_coercivity
    (A : FockHilbert H →ₗ.[ℂ] FockHilbert H) (hA : IsSelfAdjoint A)
    (w : A.domain) (hw : ‖(w : FockHilbert H)‖ = 1) (L b μ : ℝ) (hμ : 0 < μ)
    (hL : ∀ u : A.domain, ‖(u : FockHilbert H)‖ = 1 → L ≤ formEnergy A u)
    (hCoercive : ∀ u : A.domain, ‖(u : FockHilbert H)‖ = 1 →
      ∀ s : Finset ℕ,
        μ * (∑ n ∈ s, (n : ℝ) * ‖(u : FockHilbert H) n‖ ^ 2) ≤
          formEnergy A u + b) :
    ∃ x : FockHilbert H, ‖x‖ = 1 ∧ ∃ hx : x ∈ A.domain,
      A ⟨x, hx⟩ = (groundEnergy A : ℂ) • x ∧
      formEnergy A ⟨x, hx⟩ = groundEnergy A ∧
      (∀ v : A.domain, ‖(v : FockHilbert H)‖ = 1 →
        formEnergy A ⟨x, hx⟩ ≤ formEnergy A v) := by
  obtain ⟨u, hu, hM, ht⟩ :=
    exists_minimizing_sequence_of_number_coercivity A w hw L b μ hμ hL hCoercive
  have hFloor := shifted_form_nonneg_of_normalized_floor A (groundEnergy A)
    (fun v hv => groundEnergy_le A L hL v hv)
  have hz : Tendsto (fun j =>
      (inner ℂ (u j : FockHilbert H)
        (A (u j) - (groundEnergy A : ℂ) • (u j : FockHilbert H))).re)
      atTop (𝓝 0) := by
    simpa only [shifted_form_eq, hu, one_pow, mul_one, sub_self] using
      ht.sub_const (groundEnergy A)
  obtain ⟨x, hxnorm, hx, hxeig⟩ :=
    exists_normalized_ground_of_number_expectation A hA (groundEnergy A)
      ((groundEnergy A + 1 + b) / μ) hFloor u hu
      (fun j => (hM j).summable) (fun j => (hM j).tsum_le) hz
  have hxenergy : formEnergy A ⟨x, hx⟩ = groundEnergy A := by
    simp only [formEnergy, hxeig, inner_smul_right, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, Complex.ofReal_re, hxnorm, one_pow, mul_one]
  refine ⟨x, hxnorm, hx, hxeig, hxenergy, ?_⟩
  intro v hv
  rw [hxenergy]
  exact groundEnergy_le A L hL v hv

end Fock
end
end RecognitionPhysics.Derivation.Foundation.NativePhotonFiniteModeGround
