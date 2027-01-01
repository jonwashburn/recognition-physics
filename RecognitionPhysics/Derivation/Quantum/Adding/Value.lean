import Mathlib
import RecognitionPhysics.Derivation.Quantum.Adding.Forced

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.Adding

open ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def laterCount (Φ : V → ℂ) (α β : ℂ) (p : V × ℂ) : ℝ := Complex.normSq (α * Φ p.1 + β * p.2)

theorem value_is_linear {Φ : V → ℂ} {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hF : FarEndBlind (laterCount Φ α β)) (hT : CommonTurnUnseen (laterCount Φ α β))
    (hW : NothingWrittenOnTheWay (laterCount Φ α β)) : ∃ ℓ : V →ₗ[ℂ] ℂ, ∀ x, Φ x = ℓ x := by
  obtain ⟨L, hL⟩ := count_is_the_square_of_a_sum (fun _ => Complex.normSq_nonneg _) hF hT hW
  set γ : ℂ := L (0, 1)
  have hsplit : ∀ x : V, ∀ y : ℂ, L (x, y) = L (x, 0) + y * γ := by
    intro x y
    have : ((x, y) : V × ℂ) = (x, 0) + y • ((0 : V), (1 : ℂ)) := by
      ext <;> simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have key : ∀ x : V, ∀ y : ℂ,
      Complex.normSq (α * Φ x + β * y) = Complex.normSq (L (x, 0) + y * γ) := by
    intro x y
    have := hL (x, y)
    unfold laterCount at this
    rw [hsplit] at this
    exact this

  have hcross : ∀ x : V, α * Φ x * conj β = L (x, 0) * conj γ := by
    intro x
    have h0 := key x 0
    have h1 := key x 1
    have hI := key x Complex.I
    have hb := key 0 1
    have h00 := key 0 0
    simp only [mul_zero, add_zero, zero_mul, mul_one, one_mul] at h0 h1 hb h00
    have hL0 : L ((0 : V), (0 : ℂ)) = 0 := by
      have : ((0 : V), (0 : ℂ)) = (0 : V × ℂ) := rfl
      rw [this, map_zero]
    rw [hL0, Complex.normSq_zero] at h00
    have hΦ0 : Φ 0 = 0 := by
      rcases mul_eq_zero.mp (Complex.normSq_eq_zero.mp h00) with h | h
      · exact absurd h hα
      · exact h
    rw [hΦ0, mul_zero, zero_add, hL0, zero_add] at hb
    have r1 : ∀ z w : ℂ, (z * conj (w * Complex.I)).re = (z * conj w).im := by
      intro z w
      simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    have r2 : ∀ z w : ℂ, (z * conj (Complex.I * w)).re = (z * conj w).im := by
      intro z w
      rw [mul_comm Complex.I w]
      exact r1 z w
    rw [Complex.normSq_add, Complex.normSq_add, h0, hb] at h1
    rw [Complex.normSq_add, Complex.normSq_add, h0, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
      hb, r1, r2] at hI
    apply Complex.ext <;> linarith
  have hden : α * conj β ≠ 0 := mul_ne_zero hα ((map_ne_zero _).mpr hβ)
  refine ⟨(conj γ / (α * conj β)) • (L.comp (LinearMap.inl ℂ V ℂ)), fun x => ?_⟩
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm (conj γ), ← hcross x]
  ring

end RecognitionPhysics.Derivation.Quantum.Adding
