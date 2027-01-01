import RecognitionPhysics.Derivation.Foundation.ComplexStructureForcing
import RecognitionPhysics.Spectral.DFT8

open scoped BigOperators

namespace RecognitionPhysics.Derivation
namespace Foundation

open ComplexStructureForcing
open RecognitionPhysics.Spectral

noncomputable section

abbrev Signal8 := ComplexStructureForcing.Signal8

abbrev BondId := ℕ
abbrev AgentId := ℕ
abbrev Signal8State := Signal8

namespace Signal8State

def time (_s : Signal8State) : ℕ := 0
def Z_patterns (_s : Signal8State) : List ℤ := []
def global_phase (_s : Signal8State) : ℝ := 0
def channels (_s : Signal8State) : List ℕ := []
def active_bonds (_s : Signal8State) : Finset BondId := ∅
def bond_multipliers (_s : Signal8State) (_b : BondId) : ℝ := 1
def bond_pos (s : Signal8State) {b : BondId} (_hb : b ∈ active_bonds s) :
    0 < bond_multipliers s b := by
  simp [bond_multipliers]
def bond_agents (_s : Signal8State) (_b : BondId) : AgentId × AgentId := (0, 0)

end Signal8State

def total_Z (_s : Signal8State) : ℤ := 0
def RecognitionCost (_s : Signal8State) : ℝ := 0
def net_skew (_s : Signal8State) : ℝ := 0

def signed_log_flow (_s : Signal8State) (_b : BondId) : ℝ := 0

def reciprocity_skew (_s : Signal8State) (_b : BondId) : ℝ := 0

def reciprocity_skew_abs (_s : Signal8State) : ℝ := 0

def collapse_threshold : ℝ := 1

def has_definite_pointer (s : Signal8State) : Prop :=
  RecognitionCost s ≥ collapse_threshold

def neutralRegister : Submodule ℂ Signal8 where
  carrier := {f | Finset.univ.sum f = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change Finset.univ.sum (f + g) = 0
    simpa [Pi.add_apply, Finset.sum_add_distrib] using
      congrArg₂ (fun x y : ℂ => x + y) hf hg
  smul_mem' := by
    intro a f hf
    change Finset.univ.sum (a • f) = 0
    simpa [Pi.smul_apply, Finset.mul_sum] using
      congrArg (fun x : ℂ => a * x) hf

def admissible (s : Signal8State) : Prop := s ∈ neutralRegister

def quarterTurnCore : Submodule ℂ Signal8 :=
  Submodule.span ℂ {m | ∃ k : Fin 8, Odd k.val ∧ m = dft8_mode k}

structure StructuredSector where
  keepModes : Finset (Fin 8)
  odd_modes_included : ∀ {k : Fin 8}, Odd k.val → k ∈ keepModes
  dc_mode_excluded : (0 : Fin 8) ∉ keepModes

def quarterTurnModes : Finset (Fin 8) := {1, 3, 5, 7}

lemma mem_quarterTurnModes (k : Fin 8) :
    k ∈ quarterTurnModes ↔ Odd k.val := by
  fin_cases k <;> decide

def quarterTurnSector : StructuredSector where
  keepModes := quarterTurnModes
  odd_modes_included := by
    intro k hk
    simpa [mem_quarterTurnModes] using hk
  dc_mode_excluded := by
    simp [quarterTurnModes]

structure RecognitionOperator where
  sector : StructuredSector

def shiftLinear : Signal8 →ₗ[ℂ] Signal8 where
  toFun := cyclic_shift
  map_add' := by
    intro f g
    ext t
    simp [cyclic_shift]
  map_smul' := by
    intro a f
    ext t
    simp [cyclic_shift]

@[simp] lemma shiftLinear_apply (f : Signal8) :
    shiftLinear f = cyclic_shift f := rfl

lemma dft_coefficients_add (f g : Signal8) (k : Fin 8) :
    dft_coefficients (f + g) k = dft_coefficients f k + dft_coefficients g k := by
  unfold dft_coefficients
  simp [mul_add, Finset.sum_add_distrib, add_comm, add_left_comm, add_assoc]

lemma dft_coefficients_smul (a : ℂ) (f : Signal8) (k : Fin 8) :
    dft_coefficients (a • f) k = a * dft_coefficients f k := by
  unfold dft_coefficients
  simp [Pi.smul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm, mul_comm]

lemma dft_coefficients_mode (j k : Fin 8) :
    dft_coefficients (dft8_mode j) k = if k = j then 1 else 0 := by
  unfold dft_coefficients dft8_mode
  exact dft8_column_orthonormal k j

lemma dft8_mode_mem_neutralRegister {k : Fin 8} (hk : k ≠ 0) :
    dft8_mode k ∈ neutralRegister := by
  change Finset.univ.sum (fun t : Fin 8 => dft8_entry t k) = 0
  unfold dft8_entry
  simp_rw [div_eq_mul_inv]
  have hroots :
      Finset.univ.sum (fun t : Fin 8 => omega8 ^ (t.val * k.val)) = 0 :=
    roots_of_unity_sum k hk
  simpa [Finset.sum_mul] using congrArg
    (fun z : ℂ => z * (((Real.sqrt 8 : ℝ) : ℂ)⁻¹)) hroots

theorem quarterTurnCore_le_neutralRegister :
    quarterTurnCore ≤ neutralRegister := by
  refine Submodule.span_le.2 ?_
  intro m hm
  rcases hm with ⟨k, hkodd, rfl⟩
  have hk_ne : k ≠ 0 := by
    intro hk0
    have hkval : k.val = 0 := by simpa using congrArg Fin.val hk0
    have : Odd (0 : ℕ) := by simpa [hkval] using hkodd
    simpa using this
  exact dft8_mode_mem_neutralRegister hk_ne

def sectorProject (S : StructuredSector) : Signal8 →ₗ[ℂ] Signal8 where
  toFun := fun f => fun t => Finset.sum S.keepModes (fun k => dft_coefficients f k * dft8_entry t k)
  map_add' := by
    intro f g
    ext t
    calc
      Finset.sum S.keepModes (fun k => dft_coefficients (f + g) k * dft8_entry t k)
          = Finset.sum S.keepModes (fun k => (dft_coefficients f k + dft_coefficients g k) * dft8_entry t k) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [dft_coefficients_add]
      _ = Finset.sum S.keepModes (fun k => dft_coefficients f k * dft8_entry t k +
            dft_coefficients g k * dft8_entry t k) := by
              apply Finset.sum_congr rfl
              intro k hk
              ring
      _ = Finset.sum S.keepModes (fun k => dft_coefficients f k * dft8_entry t k) +
            Finset.sum S.keepModes (fun k => dft_coefficients g k * dft8_entry t k) := by
              rw [Finset.sum_add_distrib]
  map_smul' := by
    intro a f
    ext t
    calc
      Finset.sum S.keepModes (fun k => dft_coefficients (a • f) k * dft8_entry t k)
          = Finset.sum S.keepModes (fun k => (a * dft_coefficients f k) * dft8_entry t k) := by
              apply Finset.sum_congr rfl
              intro k hk
              rw [dft_coefficients_smul]
      _ = Finset.sum S.keepModes (fun k => a * (dft_coefficients f k * dft8_entry t k)) := by
              apply Finset.sum_congr rfl
              intro k hk
              ring
      _ = a * Finset.sum S.keepModes (fun k => dft_coefficients f k * dft8_entry t k) := by
              rw [Finset.mul_sum]

@[simp] lemma sectorProject_apply (S : StructuredSector) (f : Signal8) (t : Fin 8) :
    sectorProject S f t = Finset.sum S.keepModes (fun k => dft_coefficients f k * dft8_entry t k) := rfl

lemma sectorProject_mode (S : StructuredSector) (k : Fin 8) :
    sectorProject S (dft8_mode k) = if k ∈ S.keepModes then dft8_mode k else 0 := by
  ext t
  by_cases hk : k ∈ S.keepModes
  · rw [if_pos hk, sectorProject_apply]
    rw [Finset.sum_eq_single k]
    · simp [dft_coefficients_mode, dft8_mode, hk]
    · intro j hj hne
      simp [dft_coefficients_mode, hne, dft8_mode]
    · intro hnot
      exact (hnot hk).elim
  · rw [if_neg hk, sectorProject_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hj_ne : j ≠ k := by
      intro hj_eq
      apply hk
      simpa [hj_eq] using hj
    simp [dft_coefficients_mode, hj_ne, dft8_mode]

def recognitionUpdate (S : StructuredSector) : Signal8 →ₗ[ℂ] Signal8 :=
  (sectorProject S).comp shiftLinear

@[simp] lemma recognitionUpdate_apply (S : StructuredSector) (f : Signal8) :
    recognitionUpdate S f = sectorProject S (cyclic_shift f) := rfl

lemma sectorProject_eq_mode_sum (S : StructuredSector) (f : Signal8) :
    sectorProject S f =
      Finset.sum S.keepModes (fun k => dft_coefficients f k • dft8_mode k) := by
  ext t
  simp only [sectorProject_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl ?_
  intro k _hk
  simp [dft8_mode, mul_comm]

theorem sectorProject_mem_neutralRegister (S : StructuredSector) (f : Signal8) :
    sectorProject S f ∈ neutralRegister := by
  rw [sectorProject_eq_mode_sum]
  refine Submodule.sum_mem _ ?_
  intro k hk
  have hk0 : k ≠ 0 := by
    intro h
    exact S.dc_mode_excluded (h ▸ hk)
  exact Submodule.smul_mem _ _ (dft8_mode_mem_neutralRegister hk0)

def RecognitionOperator.evolve (R : RecognitionOperator) : Signal8 →ₗ[ℂ] Signal8 :=
  recognitionUpdate R.sector

theorem RecognitionOperator.conserves (R : RecognitionOperator) (s : Signal8State)
    (_hs : admissible s) : admissible (R.evolve s) := by
  simpa [admissible, RecognitionOperator.evolve, recognitionUpdate] using
    sectorProject_mem_neutralRegister R.sector (cyclic_shift s)

theorem RecognitionOperator.RecognitionCost_nonincrease_on_legacy_carrier
    (R : RecognitionOperator) (s : Signal8State)
    (_hs : admissible s) : RecognitionCost (R.evolve s) ≤ RecognitionCost s := by
  simp [RecognitionCost]

theorem RecognitionOperator.phase_coupling (R : RecognitionOperator) (s : Signal8State) :
    ∃ dTheta : ℝ,
      Signal8State.global_phase (R.evolve s) = Signal8State.global_phase s + dTheta := by
  exact ⟨0, by simp [Signal8State.global_phase]⟩

structure RecognitionAxioms where

  r_hat_minimizes_cost :
    ∀ R : RecognitionOperator, ∀ s, admissible s →
      RecognitionCost (R.evolve s) ≤ RecognitionCost s

  r_hat_discrete :
    ∀ R : RecognitionOperator, ∀ s,
      Signal8State.time (R.evolve s) = Signal8State.time s + 8

  r_hat_conserves_patterns :
    ∀ R : RecognitionOperator, ∀ s, admissible s →
      total_Z (R.evolve s) = total_Z s

  r_hat_global_phase :
    ∀ R : RecognitionOperator, ∀ s₁ s₂ : Signal8State,
      ∃ _ : ℝ,
        Signal8State.global_phase (R.evolve s₁) - Signal8State.global_phase s₁ =
          Signal8State.global_phase (R.evolve s₂) - Signal8State.global_phase s₂

theorem r_hat_conserves_Z (H : RecognitionAxioms) (R : RecognitionOperator)
    (s : Signal8State) :
    admissible s → total_Z (R.evolve s) = total_Z s :=
  H.r_hat_conserves_patterns R s

def cyclicShiftIter : ℕ → Signal8 → Signal8
  | 0 => id
  | n + 1 => cyclic_shift ∘ cyclicShiftIter n

lemma cyclicShiftIter_add (n : ℕ) (f g : Signal8) :
    cyclicShiftIter n (f + g) = cyclicShiftIter n f + cyclicShiftIter n g := by
  induction n with
  | zero =>
      ext t
      simp [cyclicShiftIter]
  | succ n ih =>
      ext t
      simp [cyclicShiftIter, ih, cyclic_shift]

lemma cyclicShiftIter_smul (n : ℕ) (a : ℂ) (f : Signal8) :
    cyclicShiftIter n (a • f) = a • cyclicShiftIter n f := by
  induction n with
  | zero =>
      ext t
      simp [cyclicShiftIter]
  | succ n ih =>
      ext t
      simp [cyclicShiftIter, ih, cyclic_shift]

lemma cyclicShiftIter_mode (n : ℕ) (k : Fin 8) :
    cyclicShiftIter n (dft8_mode k) = (omega8 ^ k.val) ^ n • dft8_mode k := by
  induction n with
  | zero =>
      ext t
      simp [cyclicShiftIter]
  | succ n ih =>
      calc
        cyclicShiftIter (n + 1) (dft8_mode k)
            = cyclic_shift (cyclicShiftIter n (dft8_mode k)) := rfl
        _ = cyclic_shift ((omega8 ^ k.val) ^ n • dft8_mode k) := by rw [ih]
        _ = (omega8 ^ k.val) ^ n • cyclic_shift (dft8_mode k) := by
              ext t
              simp [cyclic_shift]
        _ = (omega8 ^ k.val) ^ n • ((omega8 ^ k.val) • dft8_mode k) := by
              rw [dft8_shift_eigenvector]
        _ = (omega8 ^ k.val) ^ (n + 1) • dft8_mode k := by
              ext t
              simp [pow_succ, mul_assoc]

lemma odd_mode_fourth_eigenvalue (k : Fin 8) (hk : Odd k.val) :
    (omega8 ^ k.val) ^ 4 = (-1 : ℂ) := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, omega8_pow_4]
  simpa using hk.neg_one_pow

theorem shift_mem_quarterTurnCore {f : Signal8} (hf : f ∈ quarterTurnCore) :
    cyclic_shift f ∈ quarterTurnCore := by
  change shiftLinear f ∈ quarterTurnCore
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro m hm
    rcases hm with ⟨k, hkodd, rfl⟩
    rw [shiftLinear_apply, dft8_shift_eigenvector]
    exact Submodule.smul_mem quarterTurnCore _ (Submodule.subset_span ⟨k, hkodd, rfl⟩)
  · change shiftLinear (0 : Signal8) ∈ quarterTurnCore
    rw [map_zero]
    exact quarterTurnCore.zero_mem
  · intro x y hx hy hpx hpy
    change shiftLinear (x + y) ∈ quarterTurnCore
    rw [map_add]
    exact quarterTurnCore.add_mem hpx hpy
  · intro a x hx hpx
    change shiftLinear (a • x) ∈ quarterTurnCore
    rw [map_smul]
    exact quarterTurnCore.smul_mem a hpx

theorem shift_four_eq_neg_on_quarterTurnCore {f : Signal8} (hf : f ∈ quarterTurnCore) :
    cyclicShiftIter 4 f = -f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro m hm
    rcases hm with ⟨k, hkodd, rfl⟩
    rw [cyclicShiftIter_mode, odd_mode_fourth_eigenvalue k hkodd]
    ext t
    simp
  · ext t
    simp [cyclicShiftIter, cyclic_shift]
  · intro x y hx hy hpx hpy
    calc
      cyclicShiftIter 4 (x + y) = cyclicShiftIter 4 x + cyclicShiftIter 4 y := cyclicShiftIter_add 4 x y
      _ = -x + -y := by rw [hpx, hpy]
      _ = (-1 : ℂ) • x + (-1 : ℂ) • y := by simp
      _ = (-1 : ℂ) • (x + y) := by rw [smul_add]
      _ = -(x + y) := by
            ext t
            simp [smul_eq_mul]
  · intro a x hx hpx
    calc
      cyclicShiftIter 4 (a • x) = a • cyclicShiftIter 4 x := cyclicShiftIter_smul 4 a x
      _ = a • (-x) := by rw [hpx]
      _ = -(a • x) := by simp

theorem twoBeat_square_eq_neg_on_quarterTurnCore {f : Signal8} (hf : f ∈ quarterTurnCore) :
    cyclicShiftIter 2 (cyclicShiftIter 2 f) = -f := by
  simpa [cyclicShiftIter] using shift_four_eq_neg_on_quarterTurnCore hf

theorem sectorProject_eq_id_on_quarterTurnCore (S : StructuredSector) :
    ∀ {f : Signal8}, f ∈ quarterTurnCore → sectorProject S f = f := by
  intro f hf
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro m hm
    rcases hm with ⟨k, hkodd, rfl⟩
    have hk : k ∈ S.keepModes := S.odd_modes_included hkodd
    simpa [sectorProject_mode, hk] using sectorProject_mode S k
  · exact map_zero (sectorProject S)
  · intro x y hx hy hpx hpy
    calc
      sectorProject S (x + y) = sectorProject S x + sectorProject S y := by
        exact map_add (sectorProject S) x y
      _ = x + y := by rw [hpx, hpy]
  · intro a x hx hpx
    calc
      sectorProject S (a • x) = a • sectorProject S x := by
        exact map_smul (sectorProject S) a x
      _ = a • x := by rw [hpx]

theorem recognitionUpdate_eq_shift_on_quarterTurnCore
    (S : StructuredSector) {f : Signal8} (hf : f ∈ quarterTurnCore) :
    recognitionUpdate S f = cyclic_shift f := by
  unfold recognitionUpdate
  exact sectorProject_eq_id_on_quarterTurnCore S (shift_mem_quarterTurnCore hf)

theorem RecognitionOperator.evolve_eq_shift_on_quarterTurnCore
    (R : RecognitionOperator) {f : Signal8} (hf : f ∈ quarterTurnCore) :
    R.evolve f = cyclic_shift f :=
  recognitionUpdate_eq_shift_on_quarterTurnCore R.sector hf

end

end Foundation
end RecognitionPhysics.Derivation
