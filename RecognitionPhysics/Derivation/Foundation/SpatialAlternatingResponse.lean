import Mathlib

namespace RecognitionPhysics.Derivation.Foundation.SpatialAlternatingResponse

def halfTurnSign {D : ℕ} (a b i : Fin D) : ℝ :=
  if i = a ∨ i = b then -1 else 1

def RepeatedInputZero {D : ℕ} (T : Fin D → Fin D → Fin D → ℝ) : Prop :=
  ∀ i k, T i i k = 0

def HalfTurnInvariant {D : ℕ} (T : Fin D → Fin D → Fin D → ℝ) : Prop :=
  ∀ a b : Fin D, a ≠ b → ∀ i j k,
    T i j k = halfTurnSign a b i * halfTurnSign a b j *
      halfTurnSign a b k * T i j k

theorem nonzero_response_forces_three {D : ℕ}
    (T : Fin D → Fin D → Fin D → ℝ)
    (hzero : RepeatedInputZero T) (hrot : HalfTurnInvariant T)
    (hne : ∃ i j k, T i j k ≠ 0) : D = 3 := by
  obtain ⟨i, j, k, hT⟩ := hne
  have hij : i ≠ j := by
    intro h
    subst j
    exact hT (hzero i k)
  have hki : k ≠ i := by
    intro h
    subst k
    have hr := hrot i j hij i j i
    simp [halfTurnSign, hij, Ne.symm hij] at hr
    apply hT
    linarith
  have hkj : k ≠ j := by
    intro h
    subst k
    have hr := hrot i j hij i j j
    simp [halfTurnSign, hij, Ne.symm hij] at hr
    apply hT
    linarith
  have cover : ∀ l : Fin D, l = i ∨ l = j ∨ l = k := by
    intro l
    by_contra h
    push_neg at h
    obtain ⟨hli, hlj, hlk⟩ := h
    have hr := hrot k l (Ne.symm hlk) i j k
    simp [halfTurnSign, hki, Ne.symm hki, hkj, Ne.symm hkj,
      hli, Ne.symm hli, hlj, Ne.symm hlj] at hr
    apply hT
    linarith
  have hall : (Finset.univ : Finset (Fin D)) = {i, j, k} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact cover l
  have hc := congrArg Finset.card hall
  simpa [hij, hki, Ne.symm hki, hkj, Ne.symm hkj] using hc

theorem four_direction_response_zero
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hzero : RepeatedInputZero T) (hrot : HalfTurnInvariant T) :
    ∀ i j k, T i j k = 0 := by
  intro i j k
  by_contra h
  have hd := nonzero_response_forces_three T hzero hrot ⟨i, j, k, h⟩
  norm_num at hd

def epsilon (i j k : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) then 1
  else if (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨
      (i = 0 ∧ j = 2 ∧ k = 1) then -1 else 0

theorem epsilon_repeated_input_zero : RepeatedInputZero epsilon := by
  intro i k
  fin_cases i <;> fin_cases k <;> norm_num [epsilon, Fin.ext_iff]

theorem epsilon_alternating (i j k : Fin 3) : epsilon i j k = -epsilon j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [epsilon, Fin.ext_iff]

theorem epsilon_halfTurnInvariant : HalfTurnInvariant epsilon := by
  intro a b hab i j k
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [epsilon, halfTurnSign, Fin.ext_iff] at *

theorem criterion_nonvacuous :
    ∃ T : Fin 3 → Fin 3 → Fin 3 → ℝ,
      RepeatedInputZero T ∧ HalfTurnInvariant T ∧ ∃ i j k, T i j k ≠ 0 := by
  refine ⟨epsilon, epsilon_repeated_input_zero, epsilon_halfTurnInvariant, 0, 1, 2, ?_⟩
  norm_num [epsilon, Fin.ext_iff]

end RecognitionPhysics.Derivation.Foundation.SpatialAlternatingResponse
