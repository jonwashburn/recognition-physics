import Mathlib
import RecognitionPhysics.Derivation.Foundation.ForceFromComparisons.ScreenedFalls

set_option autoImplicit false

namespace RecognitionPhysics.Derivation.Foundation.ForceFromComparisons

noncomputable section

def levelUpWeight {n : ℕ} (A : Fin n → Fin n → ℝ) (ℓ : Fin n → ℕ) (i : Fin n) : ℝ :=
  ∑ j, A i j * (if ℓ j = ℓ i + 1 then 1 else 0)

def levelDownWeight {n : ℕ} (A : Fin n → Fin n → ℝ) (ℓ : Fin n → ℕ) (i : Fin n) : ℝ :=
  ∑ j, A i j * (if ℓ j + 1 = ℓ i then 1 else 0)

theorem level_field_net {n : ℕ} (A : Fin n → Fin n → ℝ) (ℓ : Fin n → ℕ) (c κ : ℝ)
    (hlev : ∀ i j, A i j ≠ 0 → (ℓ j = ℓ i + 1 ∨ ℓ j = ℓ i ∨ ℓ j + 1 = ℓ i)) (i : Fin n) :
    netOut A (fun k => c * Real.exp (-(κ * ℓ k))) i =
      c * Real.exp (-(κ * ℓ i)) * ((1 - Real.exp (-κ)) * levelUpWeight A ℓ i + (1 - Real.exp κ) * levelDownWeight A ℓ i) := by
  unfold netOut levelUpWeight levelDownWeight
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  by_cases hA : A i j = 0
  · rw [hA]
    ring
  · rcases hlev i j hA with h | h | h
    · have h1 : ¬ (ℓ j + 1 = ℓ i) := by omega
      rw [if_pos h, if_neg h1, h]
      push_cast
      have e : Real.exp (-(κ * ((ℓ i : ℝ) + 1))) = Real.exp (-(κ * ℓ i)) * Real.exp (-κ) := by
        rw [← Real.exp_add]
        ring_nf
      rw [e]
      ring
    · have h1 : ¬ (ℓ j = ℓ i + 1) := by omega
      have h2 : ¬ (ℓ j + 1 = ℓ i) := by omega
      rw [if_neg h1, if_neg h2, h]
      ring
    · have h1 : ¬ (ℓ j = ℓ i + 1) := by omega
      rw [if_neg h1, if_pos h, ← h]
      push_cast
      have e : Real.exp (-(κ * (ℓ j : ℝ))) = Real.exp (-(κ * ((ℓ j : ℝ) + 1))) * Real.exp κ := by
        rw [← Real.exp_add]
        ring_nf
      rw [e]
      ring

theorem level_field_is_super {n : ℕ} (A : Fin n → Fin n → ℝ) (ℓ : Fin n → ℕ) (e : Fin n → ℝ) (μ c κ : ℝ) (a : Fin n)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hcosh : 2 * Real.cosh κ ≤ 2 + μ) (he : ∀ i, 0 ≤ e i)
    (hlev : ∀ i j, A i j ≠ 0 → (ℓ j = ℓ i + 1 ∨ ℓ j = ℓ i ∨ ℓ j + 1 = ℓ i))
    (hbal : ∀ i, i ≠ a → levelDownWeight A ℓ i ≤ levelUpWeight A ℓ i + e i) (hdown : ∀ i, levelDownWeight A ℓ i ≤ 1)
    (hdown0 : ∀ i, 0 ≤ levelDownWeight A ℓ i) :
    ∀ i, i ≠ a → 0 ≤ groundedOut A (fun k => μ + e k) (fun k => c * Real.exp (-(κ * ℓ k))) i := by
  intro i hi
  unfold groundedOut
  rw [level_field_net A ℓ c κ hlev i]
  set ψ := c * Real.exp (-(κ * ℓ i)) with hψ
  have hψ0 : 0 ≤ ψ := mul_nonneg hc (Real.exp_pos _).le
  have hm : 0 ≤ 1 - Real.exp (-κ) := by
    have : Real.exp (-κ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hcoshdef : 2 * Real.cosh κ = Real.exp κ + Real.exp (-κ) := by
    rw [Real.cosh_eq]
    ring
  have hup : (1 - Real.exp (-κ)) * levelDownWeight A ℓ i ≤ (1 - Real.exp (-κ)) * levelUpWeight A ℓ i + e i := by
    have h1 := mul_le_mul_of_nonneg_left (hbal i hi) hm
    have h2 : (1 - Real.exp (-κ)) * e i ≤ e i := by nlinarith [he i, Real.exp_pos (-κ)]
    nlinarith [h1, h2]
  have hk : 0 ≤ Real.exp κ + Real.exp (-κ) - 2 := by linarith [Real.cosh_le_cosh.mpr (show |0| ≤ |κ| by simp [abs_nonneg]), Real.cosh_zero]
  have hd : levelDownWeight A ℓ i * (Real.exp κ + Real.exp (-κ) - 2) ≤ Real.exp κ + Real.exp (-κ) - 2 := by
    nlinarith [hdown i, hdown0 i, hk]
  have hinner : -(μ + e i) ≤ (1 - Real.exp (-κ)) * levelUpWeight A ℓ i + (1 - Real.exp κ) * levelDownWeight A ℓ i := by
    nlinarith [hup, hd, hcosh, hcoshdef]
  show 0 ≤ ψ * ((1 - Real.exp (-κ)) * levelUpWeight A ℓ i + (1 - Real.exp κ) * levelDownWeight A ℓ i) + (μ + e i) * ψ
  nlinarith [mul_le_mul_of_nonneg_left hinner hψ0]

theorem screened_reach {n : ℕ} (A : Fin n → Fin n → ℝ) (ℓ : Fin n → ℕ) (e : Fin n → ℝ) (μ κ : ℝ) (φ : Fin n → ℝ)
    (a : Fin n) (hμ : 0 < μ) (he : ∀ i, 0 ≤ e i) (hA : ∀ i j, 0 ≤ A i j) (hκ : 0 ≤ κ) (hcosh : 2 * Real.cosh κ ≤ 2 + μ)
    (hla : ℓ a = 0) (hlev : ∀ i j, A i j ≠ 0 → (ℓ j = ℓ i + 1 ∨ ℓ j = ℓ i ∨ ℓ j + 1 = ℓ i))
    (hbal : ∀ i, i ≠ a → levelDownWeight A ℓ i ≤ levelUpWeight A ℓ i + e i) (hdown : ∀ i, levelDownWeight A ℓ i ≤ 1)
    (hlaw : ∀ i, i ≠ a → groundedOut A (fun k => μ + e k) φ i = 0) (hφa : 0 ≤ φ a) :
    ∀ i, φ i ≤ φ a * Real.exp (-(κ * ℓ i)) := by
  have hdown0 : ∀ i, 0 ≤ levelDownWeight A ℓ i := fun i =>
    Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (by split_ifs <;> norm_num))
  have hsuper := level_field_is_super A ℓ e μ (φ a) κ a hφa hκ hcosh he hlev hbal hdown hdown0
  have hcmp := screened_comparison A (fun k => μ + e k) (fun k => by linarith [he k]) hA φ
    (fun k => φ a * Real.exp (-(κ * ℓ k))) a
    (fun i hi => le_of_eq (hlaw i hi)) hsuper (by simp [hla])
  intro i
  exact hcmp i

def screenChainBond : Fin 3 → Fin 3 → ℝ := fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

def screenChainLevel : Fin 3 → ℕ := fun i => i.val

def screenChainFar : Fin 3 → ℝ := fun i => if i.val = 2 then 1 else 0

theorem chain_meets_levels :
    (∀ i j, screenChainBond i j ≠ 0 → (screenChainLevel j = screenChainLevel i + 1 ∨ screenChainLevel j = screenChainLevel i ∨ screenChainLevel j + 1 = screenChainLevel i)) ∧
      (∀ i, i ≠ 0 → levelDownWeight screenChainBond screenChainLevel i ≤ levelUpWeight screenChainBond screenChainLevel i + screenChainFar i) ∧
      (∀ i, levelDownWeight screenChainBond screenChainLevel i ≤ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [screenChainBond, screenChainLevel] at h ⊢
  · intro i hi
    fin_cases i <;> simp [levelDownWeight, levelUpWeight, screenChainBond, screenChainLevel, screenChainFar, Fin.sum_univ_three] at hi ⊢
  · intro i
    fin_cases i <;> simp [levelDownWeight, screenChainBond, screenChainLevel, Fin.sum_univ_three]

def screenLineBond (m : ℕ) : Fin (m + 1) → Fin (m + 1) → ℝ := fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then 1 else 0

def screenLineLevel (m : ℕ) : Fin (m + 1) → ℕ := fun i => i.val

def screenLineFar (m : ℕ) : Fin (m + 1) → ℝ := fun i => if i.val = m then 1 else 0

theorem lineA_nonneg (m : ℕ) (i j : Fin (m + 1)) : 0 ≤ screenLineBond m i j := by
  unfold screenLineBond
  split_ifs <;> norm_num

theorem line_downW_le_one (m : ℕ) (i : Fin (m + 1)) : levelDownWeight (screenLineBond m) (screenLineLevel m) i ≤ 1 := by
  unfold levelDownWeight screenLineBond screenLineLevel
  have hle : ∀ j : Fin (m + 1), (if i.val + 1 = j.val ∨ j.val + 1 = i.val then (1 : ℝ) else 0) *
      (if j.val + 1 = i.val then 1 else 0) = if j = ⟨i.val - 1, by omega⟩ ∧ 1 ≤ i.val then 1 else 0 := by
    intro j
    by_cases h : j.val + 1 = i.val
    · have hj : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [if_pos (Or.inr h), if_pos h, if_pos ⟨hj, by omega⟩]
      ring
    · rw [if_neg h, mul_zero]
      have : ¬ (j = ⟨i.val - 1, by omega⟩ ∧ 1 ≤ i.val) := by
        rintro ⟨hj, h1⟩
        apply h
        rw [hj]
        simp
        omega
      rw [if_neg this]
  rw [Finset.sum_congr rfl (fun j _ => hle j)]
  by_cases h1 : 1 ≤ i.val
  · simp [h1]
  · simp [h1]

theorem line_meets_levels (m : ℕ) :
    (∀ i j, screenLineBond m i j ≠ 0 → (screenLineLevel m j = screenLineLevel m i + 1 ∨ screenLineLevel m j = screenLineLevel m i ∨ screenLineLevel m j + 1 = screenLineLevel m i)) ∧
      (∀ i, i ≠ 0 → levelDownWeight (screenLineBond m) (screenLineLevel m) i ≤ levelUpWeight (screenLineBond m) (screenLineLevel m) i + screenLineFar m i) ∧
      (∀ i, levelDownWeight (screenLineBond m) (screenLineLevel m) i ≤ 1) := by
  refine ⟨?_, ?_, line_downW_le_one m⟩
  · intro i j h
    unfold screenLineBond at h
    unfold screenLineLevel
    split_ifs at h with hh
    · omega
    · exact absurd rfl h
  · intro i hi
    have hd := line_downW_le_one m i
    have hup0 : 0 ≤ levelUpWeight (screenLineBond m) (screenLineLevel m) i := Finset.sum_nonneg (fun j _ =>
      mul_nonneg (lineA_nonneg m i j) (by split_ifs <;> norm_num))
    by_cases him : i.val = m
    · have he : screenLineFar m i = 1 := by unfold screenLineFar; rw [if_pos him]
      rw [he]
      linarith
    · have hlt : i.val + 1 < m + 1 := by omega
      have hterm : screenLineBond m i ⟨i.val + 1, hlt⟩ * (if screenLineLevel m ⟨i.val + 1, hlt⟩ = screenLineLevel m i + 1 then 1 else 0) = 1 := by
        unfold screenLineBond screenLineLevel
        simp
      have hge : 1 ≤ levelUpWeight (screenLineBond m) (screenLineLevel m) i := by
        unfold levelUpWeight
        calc (1 : ℝ) = screenLineBond m i ⟨i.val + 1, hlt⟩ * (if screenLineLevel m ⟨i.val + 1, hlt⟩ = screenLineLevel m i + 1 then 1 else 0) := hterm.symm
          _ ≤ ∑ j, screenLineBond m i j * (if screenLineLevel m j = screenLineLevel m i + 1 then 1 else 0) :=
            Finset.single_le_sum (f := fun j => screenLineBond m i j * (if screenLineLevel m j = screenLineLevel m i + 1 then 1 else 0))
              (fun j _ => mul_nonneg (lineA_nonneg m i j) (by split_ifs <;> norm_num)) (Finset.mem_univ _)
      have he0 : 0 ≤ screenLineFar m i := by unfold screenLineFar; split_ifs <;> norm_num
      linarith

theorem screened_line_reach (m : ℕ) (μ κ : ℝ) (φ : Fin (m + 1) → ℝ) (hμ : 0 < μ) (hκ : 0 ≤ κ) (hcosh : 2 * Real.cosh κ ≤ 2 + μ)
    (hlaw : ∀ i, i ≠ 0 → groundedOut (screenLineBond m) (fun k => μ + screenLineFar m k) φ i = 0) (hφ0 : 0 ≤ φ 0) :
    ∀ i, φ i ≤ φ 0 * Real.exp (-(κ * (screenLineLevel m i : ℝ))) := by
  obtain ⟨h1, h2, h3⟩ := line_meets_levels m
  have he : ∀ i, 0 ≤ screenLineFar m i := fun i => by unfold screenLineFar; split_ifs <;> norm_num
  have hla : screenLineLevel m 0 = 0 := by simp [screenLineLevel]
  exact screened_reach (screenLineBond m) (screenLineLevel m) (screenLineFar m) μ κ φ 0 hμ he (lineA_nonneg m) hκ hcosh hla h1 h2 h3 hlaw hφ0

end

end RecognitionPhysics.Derivation.Foundation.ForceFromComparisons
