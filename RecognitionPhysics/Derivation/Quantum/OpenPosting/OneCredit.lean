import Mathlib
import RecognitionPhysics.Derivation.Quantum.OpenPosting.Turn

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.OpenPosting

def OwesOneCredit {ι : Type*} [Fintype ι] (a : ι → ℂ) : Prop := ∑ j, Complex.normSq (a j) = 1

theorem owing_one_credit_keeps_each_mode {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℂ)
    (hkeep : ∀ a : ι → ℂ, OwesOneCredit a → OwesOneCredit (fun j => g j * a j)) (j : ι) :
    Complex.normSq (g j) = 1 := by
  have hj : OwesOneCredit (Pi.single j (1 : ℂ)) := by
    unfold OwesOneCredit
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [Pi.single_apply, hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  have h := hkeep _ hj
  unfold OwesOneCredit at h
  rw [Finset.sum_eq_single j] at h
  · simpa using h
  · intro b _ hb; simp [Pi.single_apply, hb]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem owing_one_credit_real_step_fixes_the_recognition {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ι → ℝ)
    (hkeep : ∀ a : ι → ℂ, OwesOneCredit a → OwesOneCredit (fun j => (g j : ℂ) * a j)) (j : ι) :
    g j ^ 2 = 1 := by
  have h := owing_one_credit_keeps_each_mode (fun j => (g j : ℂ)) hkeep j
  rw [Complex.normSq_ofReal] at h
  nlinarith [h]

end RecognitionPhysics.Derivation.Quantum.OpenPosting
