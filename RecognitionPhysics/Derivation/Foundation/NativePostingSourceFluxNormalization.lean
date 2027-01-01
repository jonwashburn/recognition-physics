import RecognitionPhysics.Derivation.Foundation.NativeRecordedChargeSource

/-!
# What a change of units preserves

The final comparison exhibits the freedom in the absolute unit.
-/

namespace RecognitionPhysics.Derivation.Foundation.NativePostingSourceFluxNormalization

open Matrix NativeRecordedChargeSource

noncomputable section

private theorem last_coordinate {α : Type*} (a b c : α) :
    (![a, b, c] : Fin 3 → α) 2 = c := rfl

def incidence (f : Fin 3 → ℝ) : Fin 2 → ℝ := ![f 0 - f 1, f 1 + f 2]

def calibratedCurrent (a : Fin 3 → ℝ) (y x : Occupation) : Fin 3 → ℝ :=
  fun i => a i * (current y x i : ℝ)

def chargeChange (q : Fin 2 → ℝ) (y x : Occupation) : Fin 2 → ℝ :=
  ![q 0 * ((y.1.val : ℝ) - x.1.val), q 1 * ((y.2.val : ℝ) - x.2.val)]

def BranchCompatible (a : Fin 3 → ℝ) (q : Fin 2 → ℝ)
    (y x : Occupation) : Prop :=
  incidence (calibratedCurrent a y x) = chargeChange q y x

def ThreeBranchesCompatible (a : Fin 3 → ℝ) (q : Fin 2 → ℝ) : Prop :=
  BranchCompatible a q (1, 0) (0, 0) ∧
  BranchCompatible a q (0, 1) (0, 0) ∧
  BranchCompatible a q (1, 1) (1, 0)

theorem three_branches_populated :
    stepBlock (1, 0) (0, 0) *ᵥ readyForward ≠ 0 ∧
    stepBlock (0, 1) (0, 0) *ᵥ readyReverse ≠ 0 ∧
    stepBlock (1, 1) (1, 0) *ᵥ (-dressedForward) ≠ 0 := by
  decide +kernel

theorem three_branches_iff_common_unit (a : Fin 3 → ℝ) (q : Fin 2 → ℝ) :
    ThreeBranchesCompatible a q ↔
      ∃ s : ℝ, a = (fun _ => s) ∧ q = (fun _ => s) := by
  constructor
  · rintro ⟨hf, hr, hs⟩
    have hf0 := congrFun hf 0
    have hr1 := congrFun hr 1
    have hs0 := congrFun hs 0
    have hs1 := congrFun hs 1
    norm_num [incidence, calibratedCurrent, chargeChange, current,
      last_coordinate] at hf0 hr1 hs0 hs1
    refine ⟨a 1, ?_, ?_⟩
    · funext i
      fin_cases i <;> dsimp <;> linarith
    · funext i
      fin_cases i <;> dsimp <;> linarith
  · rintro ⟨s, rfl, rfl⟩
    norm_num [ThreeBranchesCompatible, BranchCompatible, incidence,
      calibratedCurrent, chargeChange, current, last_coordinate]

theorem common_unit_compatible (s : ℝ) (y x : Occupation) :
    BranchCompatible (fun _ => s) (fun _ => s) y x := by
  ext i
  fin_cases i <;>
    norm_num [incidence, calibratedCurrent, chargeChange, current] <;> push_cast <;> ring

theorem native_source_flux_normalization (a : Fin 3 → ℝ) (q : Fin 2 → ℝ) :
    (∀ y x : Occupation, BranchCompatible a q y x) ↔
      ∃ s : ℝ, a = (fun _ => s) ∧ q = (fun _ => s) := by
  constructor
  · intro h
    exact (three_branches_iff_common_unit a q).mp
      ⟨h (1, 0) (0, 0), h (0, 1) (0, 0), h (1, 1) (1, 0)⟩
  · rintro ⟨s, rfl, rfl⟩ y x
    exact common_unit_compatible s y x

theorem second_insertion_is_essential :
    BranchCompatible ![1, 2, 1] ![1, 1] (1, 0) (0, 0) ∧
    BranchCompatible ![1, 2, 1] ![1, 1] (0, 1) (0, 0) ∧
    ¬ BranchCompatible ![1, 2, 1] ![1, 1] (1, 1) (1, 0) := by
  norm_num [BranchCompatible, incidence, calibratedCurrent, chargeChange, current,
    funext_iff, Fin.forall_fin_succ, last_coordinate]

def calibratedFlux (a : Fin 3 → ℝ) (n c d : ℤ) (x : Occupation) : Fin 3 → ℝ :=
  fun i => a i * (flux n c d x i : ℝ)

theorem calibrated_field_translation (a : Fin 3 → ℝ) (n c d : ℤ)
    (y x : Occupation) :
    calibratedFlux a n c d x + calibratedCurrent a y x =
      calibratedFlux a (n + current y x 1) c d y := by
  ext i
  have h := congrFun (field_translation n c d y x) i
  have hr := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Pi.add_apply, Int.cast_add] at hr
  simp only [calibratedFlux, calibratedCurrent, Pi.add_apply]
  rw [← hr, mul_add]

theorem common_unit_gauss (s : ℝ) (n c d : ℤ) (x : Occupation) :
    incidence (calibratedFlux (fun _ => s) n c d x) =
      ![s * ((x.1.val : ℝ) - c), s * ((x.2.val : ℝ) - d)] := by
  ext i
  fin_cases i <;> norm_num [incidence, calibratedFlux, flux] <;> push_cast <;> ring

def historyCurrent (x : Occupation) : List Occupation → (Fin 3 → ℤ)
  | [] => 0
  | y :: ys => current y x + historyCurrent y ys

def finalOccupation (x : Occupation) : List Occupation → Occupation
  | [] => x
  | y :: ys => finalOccupation y ys

theorem history_field_translation (ys : List Occupation) (x : Occupation)
    (n c d : ℤ) :
    flux n c d x + historyCurrent x ys =
      flux (n + historyCurrent x ys 1) c d (finalOccupation x ys) := by
  induction ys generalizing x n with
  | nil => simp [historyCurrent, finalOccupation]
  | cons y ys ih =>
    simp only [historyCurrent, finalOccupation]
    rw [← add_assoc, field_translation, ih]
    simp only [Pi.add_apply, add_assoc]

theorem calibrated_history_translation (a : Fin 3 → ℝ) (ys : List Occupation)
    (x : Occupation) (n c d : ℤ) :
    calibratedFlux a n c d x + (fun i => a i * (historyCurrent x ys i : ℝ)) =
      calibratedFlux a (n + historyCurrent x ys 1) c d (finalOccupation x ys) := by
  ext i
  have h := congrFun (history_field_translation ys x n c d) i
  have hr := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Pi.add_apply, Int.cast_add] at hr
  simp only [calibratedFlux, Pi.add_apply]
  rw [← hr, mul_add]

def sourcePotentialPairing (s : ℝ) (A : Fin 3 → ℝ) (j : Fin 3 → ℤ) : ℝ :=
  ∑ i, A i * (s * (j i : ℝ))

theorem source_potential_unit_covariance (s u : ℝ) (hu : u ≠ 0)
    (A : Fin 3 → ℝ) (j : Fin 3 → ℤ) :
    sourcePotentialPairing (u * s) (fun i => A i / u) j =
      sourcePotentialPairing s A j := by
  apply Finset.sum_congr rfl
  intro i _
  dsimp
  field_simp [hu]

theorem absolute_unit_remains_free :
    (∀ y x, BranchCompatible (fun _ => 1) (fun _ => 1) y x) ∧
    (∀ y x, BranchCompatible (fun _ => 2) (fun _ => 2) y x) := by
  exact ⟨common_unit_compatible 1, common_unit_compatible 2⟩

end

end RecognitionPhysics.Derivation.Foundation.NativePostingSourceFluxNormalization
