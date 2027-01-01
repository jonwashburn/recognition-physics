import Mathlib
import RecognitionPhysics.Derivation.Quantum.Adding.Forced
import RecognitionPhysics.Quantum.OpenPosting.Basic

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Quantum.Adding

open ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def lone (h : ι) : ι → ℂ := fun j => if h = j then 1 else 0

def Local (count : Finset ι → (ι → ℂ) → ℝ) : Prop :=
  ∀ s (a a' : ι → ℂ), (∀ h ∈ s, a h = a' h) → count s a = count s a'

def AbsentAreSilent (count : Finset ι → (ι → ℂ) → ℝ) : Prop :=
  ∀ s (a : ι → ℂ), count s a = count (s.filter (fun h => a h ≠ 0)) a

def LoneIsItsSquare (count : Finset ι → (ι → ℂ) → ℝ) : Prop :=
  ∀ h (a : ι → ℂ), count {h} a = Complex.normSq (a h)

def EqualDebitsMeetInPhase (count : Finset ι → (ι → ℂ) → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a : ι → ℂ, a i = 1 → a j = 1 → count {i, j} a = 4

def PremisesForEverySet (count : Finset ι → (ι → ℂ) → ℝ) : Prop :=
  ∀ s, (∀ a, 0 ≤ count s a) ∧ FarEndBlind (count s) ∧ CommonTurnUnseen (count s) ∧ NothingWrittenOnTheWay (count s)

theorem filter_lone_mem {s : Finset ι} {h : ι} (hs : h ∈ s) :
    s.filter (fun k => lone h k ≠ 0) = {h} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_singleton, lone]
  constructor
  · rintro ⟨_, hk⟩
    by_contra hne
    exact hk (if_neg (Ne.symm hne))
  · rintro rfl
    exact ⟨hs, by simp⟩

theorem filter_pair_mem {s : Finset ι} {i j : ι} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :
    s.filter (fun k => (lone i + lone j) k ≠ 0) = {i, j} := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, lone, Pi.add_apply]
  constructor
  · rintro ⟨_, hk⟩
    by_contra hne
    push_neg at hne
    apply hk
    rw [if_neg (Ne.symm hne.1), if_neg (Ne.symm hne.2), add_zero]
  · rintro (rfl | rfl)
    · refine ⟨hi, ?_⟩
      split_ifs <;> simp_all
    · refine ⟨hj, ?_⟩
      split_ifs <;> simp_all

theorem credit_answers_the_summed_debit {count : Finset ι → (ι → ℂ) → ℝ} (hP : PremisesForEverySet count)
    (hLoc : Local count) (hAbs : AbsentAreSilent count) (hLone : LoneIsItsSquare count)
    (hPh : EqualDebitsMeetInPhase count) : RecognitionPhysics.Quantum.OpenPosting.ACreditAnswersTheSummedDebit count := by
  intro s a
  obtain ⟨hnn, hF, hT, hW⟩ := hP s
  obtain ⟨ℓ, hℓ⟩ := count_is_the_square_of_a_sum hnn hF hT hW
  set w : ι → ℂ := fun h => ℓ (lone h)
  have hexp : ∀ x : ι → ℂ, ℓ x = ∑ h, x h * w h := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ ℓ x]
    rfl
  have hzero : count s 0 = 0 := by rw [hℓ, map_zero, Complex.normSq_zero]

  have hoff : ∀ h, h ∉ s → w h = 0 := by
    intro h hh
    have h1 : count s (lone h) = count s 0 := hLoc s _ _ (fun k hk => by
      simp only [lone, Pi.zero_apply]
      exact if_neg (fun e => hh (by rw [e]; exact hk)))
    rw [hzero, hℓ] at h1
    exact Complex.normSq_eq_zero.mp h1

  have hone : ∀ h ∈ s, Complex.normSq (w h) = 1 := by
    intro h hh
    have h1 := hAbs s (lone h)
    rw [filter_lone_mem hh, hLone, hℓ] at h1
    simpa [lone] using h1

  have hsame : ∀ i ∈ s, ∀ j ∈ s, w i = w j := by
    intro i hi j hj
    by_cases hij : i = j
    · rw [hij]
    have h1 := hAbs s (lone i + lone j)
    rw [filter_pair_mem hi hj hij, hPh i j hij _ (by simp [lone, hij, Ne.symm hij]) (by simp [lone, hij, Ne.symm hij]),
      hℓ, map_add] at h1
    have hi1 := hone i hi
    have hj1 := hone j hj
    have hsub : Complex.normSq (w i - w j) = 0 := by
      rw [Complex.normSq_sub]
      rw [Complex.normSq_add] at h1
      simp only [w] at h1 hi1 hj1 ⊢
      linarith
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hsub)
  by_cases hs : s = ∅
  · subst hs
    rw [hLoc ∅ a 0 (fun _ h => absurd h (Finset.notMem_empty _)), hzero, Finset.sum_empty, Complex.normSq_zero]
  · obtain ⟨h0, h0s⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    set c := w h0
    have hw : ∀ h, w h = if h ∈ s then c else 0 := by
      intro h
      split_ifs with hh
      · exact hsame h hh h0 h0s
      · exact hoff h hh
    rw [hℓ, hexp]
    simp_rw [hw, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul, Complex.normSq_mul,
      hone h0 h0s, mul_one]

noncomputable def weighted (v : ι → ℂ) (s : Finset ι) (a : ι → ℂ) : ℝ := Complex.normSq (∑ h ∈ s, v h * a h)

theorem weighted_premises (v : ι → ℂ) : PremisesForEverySet (weighted v) := by
  intro s
  let ℓ : (ι → ℂ) →ₗ[ℂ] ℂ := ∑ h ∈ s, v h • LinearMap.proj h
  have hℓ : ∀ a, ℓ a = ∑ h ∈ s, v h * a h := by
    intro a
    simp [ℓ, LinearMap.sum_apply]
  have hq : weighted v s = fun a => Complex.normSq (ℓ a) := by
    funext a
    rw [weighted, hℓ]
  rw [hq]
  exact adding_meets_the_premises ℓ

theorem weighted_local (v : ι → ℂ) : Local (weighted v) := by
  intro s a a' h
  unfold weighted
  rw [Finset.sum_congr rfl (fun k hk => by rw [h k hk])]

theorem weighted_absent (v : ι → ℂ) : AbsentAreSilent (weighted v) := by
  intro s a
  unfold weighted
  rw [Finset.sum_filter]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by split_ifs with hk <;> simp_all)

noncomputable def signRule : Finset (Fin 2) → (Fin 2 → ℂ) → ℝ := weighted ![1, -1]

theorem signRule_lone : LoneIsItsSquare signRule := by
  intro h a
  fin_cases h <;> simp [signRule, weighted]

theorem signRule_not_in_phase : ¬ EqualDebitsMeetInPhase signRule := by
  intro h
  have := h 0 1 (by decide) (fun _ => 1) rfl rfl
  simp [signRule, weighted, Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)] at this

theorem signRule_not_summed : ¬ RecognitionPhysics.Quantum.OpenPosting.ACreditAnswersTheSummedDebit signRule := by
  intro h
  have := h {0, 1} (fun _ => 1)
  simp [signRule, weighted, Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide)] at this
  norm_num [Complex.normSq_apply] at this

noncomputable def weightRule : Finset (Fin 2) → (Fin 2 → ℂ) → ℝ := weighted ![2, 0]

theorem weightRule_in_phase : EqualDebitsMeetInPhase weightRule := by
  intro i j hij a hi hj
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · have h0 : a 0 = 1 := hi
    norm_num [weightRule, weighted, Finset.sum_pair (show (0 : Fin 2) ≠ 1 by decide), h0, Complex.normSq_apply]
  · have h0 : a 0 = 1 := hj
    norm_num [weightRule, weighted, Finset.sum_pair (show (1 : Fin 2) ≠ 0 by decide), h0, Complex.normSq_apply]
  · exact absurd rfl hij

theorem weightRule_not_lone : ¬ LoneIsItsSquare weightRule := by
  intro h
  have := h 1 (fun _ => 1)
  simp [weightRule, weighted] at this

theorem weightRule_not_summed : ¬ RecognitionPhysics.Quantum.OpenPosting.ACreditAnswersTheSummedDebit weightRule := by
  intro h
  have := h {1} (fun _ => 1)
  simp [weightRule, weighted] at this

end RecognitionPhysics.Derivation.Quantum.Adding
