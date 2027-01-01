import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

theorem reverse_iff_one_unit {V : Type*} [AddCommGroup V] [Module ℝ V] (JA JB : V →ₗ[ℝ] V)
    (hA : ∀ v, JA (JA v) = -v) (ψ : V) : JA (JB ψ) = -ψ ↔ JA ψ = JB ψ := by
  constructor
  · intro h
    have h2 := congrArg JA h
    rw [hA, map_neg] at h2
    exact (neg_inj.mp h2).symm
  · intro h
    rw [← h, hA]

theorem keep_iff_opposite {V : Type*} [AddCommGroup V] [Module ℝ V] (JA JB : V →ₗ[ℝ] V)
    (hA : ∀ v, JA (JA v) = -v) (ψ : V) : JA (JB ψ) = ψ ↔ JA ψ = -(JB ψ) := by
  constructor
  · intro h
    have h2 := congrArg JA h
    rw [hA] at h2
    exact h2.symm
  · intro h
    have hB : JB ψ = -(JA ψ) := by rw [h, neg_neg]
    rw [hB, map_neg, hA, neg_neg]

def oneUnitPart {V : Type*} [AddCommGroup V] [Module ℝ V] (JA JB : V →ₗ[ℝ] V) : Submodule ℝ V :=
  LinearMap.ker (JA - JB)

theorem mem_oneUnitPart {V : Type*} [AddCommGroup V] [Module ℝ V] (JA JB : V →ₗ[ℝ] V) (ψ : V) :
    ψ ∈ oneUnitPart JA JB ↔ JA ψ = JB ψ := by
  rw [oneUnitPart, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

theorem oneUnitPart_reversed {V : Type*} [AddCommGroup V] [Module ℝ V] (JA JB : V →ₗ[ℝ] V)
    (hA : ∀ v, JA (JA v) = -v) (ψ : V) (hψ : ψ ∈ oneUnitPart JA JB) : JA (JB ψ) = -ψ :=
  (reverse_iff_one_unit JA JB hA ψ).mpr ((mem_oneUnitPart JA JB ψ).mp hψ)

theorem oneUnitPart_turn_closed {V : Type*} [AddCommGroup V] [Module ℝ V] (JA JB : V →ₗ[ℝ] V)
    (hcomm : ∀ v, JA (JB v) = JB (JA v)) (ψ : V) (hψ : ψ ∈ oneUnitPart JA JB) : JA ψ ∈ oneUnitPart JA JB := by
  rw [mem_oneUnitPart] at hψ ⊢
  rw [← hcomm, ← hψ]

noncomputable def endTurn (ι : Type*) : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) :=
  (Complex.I • LinearMap.id : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)).restrictScalars ℝ

theorem endTurn_apply {ι : Type*} (ψ : ι → ℂ) : endTurn ι ψ = Complex.I • ψ := rfl

theorem endTurn_twice {ι : Type*} (ψ : ι → ℂ) : endTurn ι (endTurn ι ψ) = -ψ := by
  rw [endTurn_apply, endTurn_apply, smul_smul, Complex.I_mul_I, neg_one_smul]

theorem joint_postings_are_reversed {ι : Type*} (ψ : ι → ℂ) : endTurn ι (endTurn ι ψ) = -ψ :=
  endTurn_twice ψ

theorem joint_postings_one_unit {ι : Type*} (ψ : ι → ℂ) : ψ ∈ oneUnitPart (endTurn ι) (endTurn ι) :=
  (mem_oneUnitPart _ _ ψ).mpr rfl

def chanTurn (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![-v 1, v 0]

def turnFirst (ψ : Fin 2 × Fin 2 → ℝ) : Fin 2 × Fin 2 → ℝ := fun p => chanTurn (fun i => ψ (i, p.2)) p.1

def turnSecond (ψ : Fin 2 × Fin 2 → ℝ) : Fin 2 × Fin 2 → ℝ := fun p => chanTurn (fun j => ψ (p.1, j)) p.2

def keptState : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then 1 else 0

def reversedState : Fin 2 × Fin 2 → ℝ := fun p => if p.1 = p.2 then (if p.1 = 0 then 1 else -1) else 0

theorem real_product_has_kept_state :
    (∀ ψ, turnFirst (turnFirst ψ) = -ψ) ∧ (∀ ψ, turnSecond (turnSecond ψ) = -ψ) ∧
      turnFirst (turnSecond keptState) = keptState ∧ turnFirst (turnSecond reversedState) = -reversedState := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ
    funext p
    obtain ⟨i, j⟩ := p
    fin_cases i <;> simp [turnFirst, chanTurn]
  · intro ψ
    funext p
    obtain ⟨i, j⟩ := p
    fin_cases j <;> simp [turnSecond, chanTurn]
  · funext p
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> simp [turnFirst, turnSecond, chanTurn, keptState]
  · funext p
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j <;> simp [turnFirst, turnSecond, chanTurn, reversedState]

end RecognitionPhysics.Derivation.Quantum.OpenPosting
