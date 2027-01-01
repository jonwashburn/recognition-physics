import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.Adding

def TwoEndsCommute (D M : Type*) [Ring D] [AddCommGroup M] [Module D M] : Prop :=
  ∀ (s t : D) (x : M), s • t • x = t • s • x

def CarriesTheClock (D : Type*) [Ring D] : Prop :=
  ∃ ω : D, ω ^ 8 = 1 ∧ ω ^ 4 ≠ 1

theorem commute_of_two_ends {D M : Type*} [DivisionRing D] [AddCommGroup M] [Module D M] [NoZeroSMulDivisors D M]
    (h : TwoEndsCommute D M) {x : M} (hx : x ≠ 0) (s t : D) : s * t = t * s := by
  have := h s t x
  rw [smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at this
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hx)

theorem two_ticks_square_to_minus_one {K : Type*} [Field K] {ω : K} (h8 : ω ^ 8 = 1) (h4 : ω ^ 4 ≠ 1) :
    ω ^ 2 * ω ^ 2 = -1 := by
  have hf : (ω ^ 4 - 1) * (ω ^ 4 + 1) = 0 := by
    have : (ω ^ 4 - 1) * (ω ^ 4 + 1) = ω ^ 8 - 1 := by ring
    rw [this, h8, sub_self]
  have h41 : ω ^ 4 - 1 ≠ 0 := sub_ne_zero.mpr h4
  have := (mul_eq_zero.mp hf).resolve_left h41
  have e : ω ^ 2 * ω ^ 2 = ω ^ 4 := by ring
  rw [e]
  linear_combination this

theorem field_with_root_is_complex {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K] {j : K}
    (hj : j * j = -1) : Nonempty (K ≃ₐ[ℝ] ℂ) := by
  let φ : ℂ →ₐ[ℝ] K := Complex.liftAux j hj
  letI : Algebra ℂ K := φ.toRingHom.toAlgebra
  haveI : IsScalarTower ℝ ℂ K := IsScalarTower.of_algebraMap_eq (fun r => (φ.commutes r).symm)
  haveI : Algebra.IsIntegral ℂ K := ⟨fun x => (Algebra.IsIntegral.isIntegral (R := ℝ) x).tower_top⟩
  have hbij : Function.Bijective (algebraMap ℂ K) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨(AlgEquiv.ofBijective φ hbij).symm⟩

theorem values_are_complex {K : Type*} [Field K] [Algebra ℝ K] [FiniteDimensional ℝ K] (hc : CarriesTheClock K) :
    Nonempty (K ≃ₐ[ℝ] ℂ) := by
  obtain ⟨ω, h8, h4⟩ := hc
  exact field_with_root_is_complex (two_ticks_square_to_minus_one h8 h4)

theorem values_are_complex_of_two_ends {D M : Type*} [DivisionRing D] [Algebra ℝ D] [FiniteDimensional ℝ D]
    [AddCommGroup M] [Module D M] [NoZeroSMulDivisors D M] (h : TwoEndsCommute D M) {x : M} (hx : x ≠ 0)
    (hc : CarriesTheClock D) : Nonempty (D ≃ₐ[ℝ] ℂ) := by
  letI : Field D := { (inferInstance : DivisionRing D) with mul_comm := commute_of_two_ends h hx }
  exact values_are_complex hc

theorem real_cannot_carry_the_clock : ¬ CarriesTheClock ℝ := by
  rintro ⟨ω, h8, h4⟩
  apply h4
  have h : (ω ^ 4) ^ 2 = 1 := by rw [← pow_mul]; exact h8
  rcases sq_eq_one_iff.mp h with h1 | h1
  · exact h1
  · nlinarith [sq_nonneg (ω ^ 2)]

theorem quaternion_carries_the_clock : CarriesTheClock (Quaternion ℝ) := by
  set c : ℝ := (Real.sqrt 2)⁻¹
  have hc2 : c * c = 1 / 2 := by
    simp only [c]
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  refine ⟨⟨c, c, 0, 0⟩, ?_, ?_⟩
  · have h2 : (⟨c, c, 0, 0⟩ : Quaternion ℝ) ^ 2 = ⟨0, 1, 0, 0⟩ := by
      rw [sq]
      ext <;> simp <;> nlinarith [hc2]
    have h8 : (⟨c, c, 0, 0⟩ : Quaternion ℝ) ^ 8 = ((⟨c, c, 0, 0⟩ : Quaternion ℝ) ^ 2) ^ 4 := by rw [← pow_mul]
    rw [h8, h2]
    ext <;> simp [pow_succ]
  · have h2 : (⟨c, c, 0, 0⟩ : Quaternion ℝ) ^ 2 = ⟨0, 1, 0, 0⟩ := by
      rw [sq]
      ext <;> simp <;> nlinarith [hc2]
    have h4 : (⟨c, c, 0, 0⟩ : Quaternion ℝ) ^ 4 = ((⟨c, c, 0, 0⟩ : Quaternion ℝ) ^ 2) ^ 2 := by rw [← pow_mul]
    rw [h4, h2]
    intro h
    have := congrArg QuaternionAlgebra.re h
    simp [sq] at this
    linarith

theorem quaternion_two_ends_fail : ¬ TwoEndsCommute (Quaternion ℝ) (Quaternion ℝ) := by
  intro h
  have := h ⟨0, 1, 0, 0⟩ ⟨0, 0, 1, 0⟩ 1
  have hk := congrArg QuaternionAlgebra.imK this
  simp at hk
  linarith

end RecognitionPhysics.Derivation.Quantum.Adding
