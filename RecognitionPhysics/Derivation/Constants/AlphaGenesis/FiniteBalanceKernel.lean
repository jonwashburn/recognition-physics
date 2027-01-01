import Mathlib

/-!
# Balancing a finite symmetric kernel

The entries and weights are data. The proofs relate the balanced
kernel to a symmetric matrix and determine a stationary distribution
under the specified balance conditions.
-/

namespace RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceKernel

noncomputable section
open scoped BigOperators

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

structure Data where
  adj : S → S → ℝ
  w : S → ℝ
  g : S → ℝ
  adj_nonneg : ∀ i j, 0 ≤ adj i j
  adj_symm : ∀ i j, adj i j = adj j i
  adj_diag_zero : ∀ i, adj i i = 0
  w_pos : ∀ i, 0 < w i
  g_pos : ∀ i, 0 < g i
  balance : ∀ i, g i * (g i + ∑ j, adj i j * g j) = w i

def identity (i j : S) : ℝ := if i = j then 1 else 0

def augmented (d : Data (S := S)) (i j : S) : ℝ :=
  d.adj i j + identity i j

def totalWeight (d : Data (S := S)) : ℝ := ∑ i, d.w i

def mu (d : Data (S := S)) (i : S) : ℝ := d.w i / totalWeight d

def sq (d : Data (S := S)) (i : S) : ℝ := Real.sqrt (mu d i)

def u (d : Data (S := S)) (i : S) : ℝ := d.g i / Real.sqrt (d.w i)

def symmetricKernel (d : Data (S := S)) (i j : S) : ℝ :=
  u d i * augmented d i j * u d j

def transition (d : Data (S := S)) (i j : S) : ℝ :=
  d.g i * augmented d i j * d.g j / d.w i

def normalizedAdjacency (d : Data (S := S)) (i j : S) : ℝ :=
  d.adj i j * Real.sqrt (d.w j / d.w i)

def ExactBalanceSolutionExists (adj : S → S → ℝ) (w : S → ℝ) : Prop :=
  (∀ i j, 0 ≤ adj i j) ∧
  (∀ i j, adj i j = adj j i) ∧
  (∀ i, adj i i = 0) ∧
  (∀ i, 0 < w i) ∧
  ∃ g : S → ℝ,
    (∀ i, 0 < g i) ∧
    (∀ i, g i * (g i + ∑ j, adj i j * g j) = w i)

def L1Point := Fin 3 → ℤ

def l1Distance (x y : L1Point) : ℕ :=
  ∑ k, Int.natAbs (x k - y k)

def l1Ball (R : ℕ) := {x : L1Point // l1Distance x (fun _ => 0) ≤ R}

def NativeL1CarrierAdjacencySpec (adj : S → S → ℝ) : Prop :=
  ∃ R : ℕ, ∃ e : S ≃ l1Ball R,
    ∀ i j, adj i j =
      if l1Distance (e i).1 (e j).1 = 1 then (1 : ℝ) else 0

def ExactBalanceGSolverCorrespondence
    (adj : S → S → ℝ) (w solverOutput : S → ℝ) : Prop :=
  (∀ i, 0 < solverOutput i) ∧
  (∀ i, solverOutput i *
      (solverOutput i + ∑ j, adj i j * solverOutput j) = w i)

def ExactBalanceSolverCorrespondence
    (adj : S → S → ℝ) (w solverOutput : S → ℝ) : Prop :=
  (∀ i, 0 < solverOutput i) ∧
  (∀ i, solverOutput i *
      (solverOutput i +
        ∑ j, adj i j * Real.sqrt (w j / w i) * solverOutput j) = 1)

lemma identity_nonneg (i j : S) : 0 ≤ identity i j := by
  by_cases h : i = j <;> simp [identity, h]

lemma identity_symm (i j : S) : identity i j = identity j i := by
  unfold identity
  by_cases h : i = j
  · simp [h]
  · have h' : ¬j = i := fun hji => h hji.symm
    simp [h, h']

lemma augmented_nonneg (d : Data (S := S)) (i j : S) : 0 ≤ augmented d i j := by
  exact add_nonneg (d.adj_nonneg i j) (identity_nonneg i j)

lemma augmented_symm (d : Data (S := S)) (i j : S) :
    augmented d i j = augmented d j i := by
  unfold augmented
  rw [d.adj_symm i j, identity_symm]

lemma totalWeight_pos (d : Data (S := S)) : 0 < totalWeight d := by
  classical
  let i : S := Classical.choice (inferInstance : Nonempty S)
  have hi : 0 < d.w i := d.w_pos i
  have hle : d.w i ≤ ∑ j, d.w j := by
    exact Finset.single_le_sum (fun j _ => (d.w_pos j).le)
      (Finset.mem_univ i)
  exact lt_of_lt_of_le hi hle

lemma totalWeight_ne_zero (d : Data (S := S)) : totalWeight d ≠ 0 :=
  (totalWeight_pos d).ne'

lemma sqrt_weight_pos (d : Data (S := S)) (i : S) :
    0 < Real.sqrt (d.w i) := Real.sqrt_pos.2 (d.w_pos i)

lemma sqrt_totalWeight_pos (d : Data (S := S)) :
    0 < Real.sqrt (totalWeight d) := Real.sqrt_pos.2 (totalWeight_pos d)

lemma mu_pos (d : Data (S := S)) (i : S) : 0 < mu d i :=
  div_pos (d.w_pos i) (totalWeight_pos d)

lemma sq_pos (d : Data (S := S)) (i : S) : 0 < sq d i :=
  Real.sqrt_pos.2 (mu_pos d i)

theorem mu_sum (d : Data (S := S)) : ∑ i, mu d i = 1 := by
  unfold mu
  rw [← Finset.sum_div]
  exact div_self (totalWeight_ne_zero d)

theorem sq_sq_sum (d : Data (S := S)) : ∑ i, (sq d i) ^ 2 = 1 := by
  calc
    ∑ i, (sq d i) ^ 2 = ∑ i, mu d i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Real.sq_sqrt (mu_pos d i).le
    _ = 1 := mu_sum d

lemma sq_eq_sqrt_weight_div_sqrt_total (d : Data (S := S)) (i : S) :
    sq d i = Real.sqrt (d.w i) / Real.sqrt (totalWeight d) := by
  unfold sq mu
  rw [Real.sqrt_div (d.w_pos i).le]

lemma balance_row_sum (d : Data (S := S)) (i : S) :
    ∑ j, augmented d i j * d.g j =
      d.g i + ∑ j, d.adj i j * d.g j := by
  unfold augmented
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  have hid : ∑ j, identity i j * d.g j = d.g i := by
    simp [identity]
  rw [hid]
  simpa [add_comm]

theorem normalized_balance (d : Data (S := S)) (i : S) :
    u d i * (u d i + ∑ j, normalizedAdjacency d i j * u d j) = 1 := by
  have hwi : 0 < d.w i := d.w_pos i
  have hsi : 0 < Real.sqrt (d.w i) := sqrt_weight_pos d i
  have hwi_sq : (Real.sqrt (d.w i)) ^ 2 = d.w i := Real.sq_sqrt hwi.le
  have hsum :
      ∑ j, normalizedAdjacency d i j * u d j =
        (∑ j, d.adj i j * d.g j) / Real.sqrt (d.w i) := by
    calc
      ∑ j, normalizedAdjacency d i j * u d j =
          ∑ j, d.adj i j * d.g j / Real.sqrt (d.w i) := by
            apply Finset.sum_congr rfl
            intro j hj
            unfold normalizedAdjacency u
            rw [Real.sqrt_div (d.w_pos j).le]
            field_simp [hsi.ne', (sqrt_weight_pos d j).ne']
      _ = (∑ j, d.adj i j * d.g j) / Real.sqrt (d.w i) := by
        rw [Finset.sum_div]
  rw [hsum]
  unfold u
  field_simp [hsi.ne']
  rw [hwi_sq, d.balance i]

theorem transition_row_sum (d : Data (S := S)) (i : S) :
    ∑ j, transition d i j = 1 := by
  have hi : d.w i ≠ 0 := (d.w_pos i).ne'
  have hsum := balance_row_sum d i
  calc
    ∑ j, transition d i j =
        (d.g i / d.w i) * (∑ j, augmented d i j * d.g j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      unfold transition
      ring
    _ = (d.g i * (d.g i + ∑ j, d.adj i j * d.g j)) / d.w i := by
      rw [hsum]
      ring
    _ = 1 := by rw [d.balance i, div_self hi]

theorem transition_nonneg (d : Data (S := S)) (i j : S) :
    0 ≤ transition d i j := by
  exact div_nonneg
    (mul_nonneg (mul_nonneg (d.g_pos i).le (augmented_nonneg d i j))
      (d.g_pos j).le)
    (d.w_pos i).le

theorem transition_detailed_balance (d : Data (S := S)) (i j : S) :
    d.w i * transition d i j = d.w j * transition d j i := by
  have hi : d.w i ≠ 0 := (d.w_pos i).ne'
  have hj : d.w j ≠ 0 := (d.w_pos j).ne'
  have hab := augmented_symm d i j
  unfold transition
  field_simp [hi, hj]
  rw [hab]
  ring

theorem mu_transition_detailed_balance (d : Data (S := S)) (i j : S) :
    mu d i * transition d i j = mu d j * transition d j i := by
  have hW : totalWeight d ≠ 0 := totalWeight_ne_zero d
  calc
    mu d i * transition d i j =
        (d.w i * transition d i j) / totalWeight d := by
          unfold mu
          ring
    _ = (d.w j * transition d j i) / totalWeight d := by
          rw [transition_detailed_balance d i j]
    _ = mu d j * transition d j i := by
          unfold mu
          ring

theorem stationary (d : Data (S := S)) (j : S) :
    ∑ i, mu d i * transition d i j = mu d j := by
  calc
    ∑ i, mu d i * transition d i j =
        ∑ i, mu d j * transition d j i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact mu_transition_detailed_balance d i j
    _ = mu d j * (∑ i, transition d j i) := by
          rw [Finset.mul_sum]
    _ = mu d j := by rw [transition_row_sum d j, mul_one]

theorem symmetricKernel_symm (d : Data (S := S)) (i j : S) :
    symmetricKernel d i j = symmetricKernel d j i := by
  unfold symmetricKernel
  rw [augmented_symm d i j]
  ring

theorem symmetricKernel_eq_similarity (d : Data (S := S)) (i j : S) :
    symmetricKernel d i j = sq d i * transition d i j / sq d j := by
  have hwi : 0 < d.w i := d.w_pos i
  have hwj : 0 < d.w j := d.w_pos j
  have hW : 0 < totalWeight d := totalWeight_pos d
  have hsqi : 0 < sq d i := sq_pos d i
  have hsqj : 0 < sq d j := sq_pos d j
  have hsi : 0 < Real.sqrt (d.w i) := sqrt_weight_pos d i
  have hsj : 0 < Real.sqrt (d.w j) := sqrt_weight_pos d j
  have hst : 0 < Real.sqrt (totalWeight d) := sqrt_totalWeight_pos d
  have hsqi_sq : (sq d i) ^ 2 = mu d i := Real.sq_sqrt (mu_pos d i).le
  have hsqj_sq : (sq d j) ^ 2 = mu d j := Real.sq_sqrt (mu_pos d j).le
  have hwi_sq : (Real.sqrt (d.w i)) ^ 2 = d.w i := Real.sq_sqrt hwi.le
  have hwj_sq : (Real.sqrt (d.w j)) ^ 2 = d.w j := Real.sq_sqrt hwj.le
  have hst_sq : (Real.sqrt (totalWeight d)) ^ 2 = totalWeight d :=
    Real.sq_sqrt hW.le
  have hsi_form := sq_eq_sqrt_weight_div_sqrt_total d i
  have hsj_form := sq_eq_sqrt_weight_div_sqrt_total d j
  unfold symmetricKernel transition u
  rw [hsi_form, hsj_form]
  field_simp [hwi.ne', hwj.ne', hW.ne', hsi.ne', hsj.ne', hst.ne']
  rw [hwi_sq]
  ring

theorem symmetricKernel_mul_sq (d : Data (S := S)) (i : S) :
    ∑ j, symmetricKernel d i j * sq d j = sq d i := by
  have hsqj (j : S) : sq d j ≠ 0 := (sq_pos d j).ne'
  calc
    ∑ j, symmetricKernel d i j * sq d j =
        ∑ j, (sq d i * transition d i j / sq d j) * sq d j := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [symmetricKernel_eq_similarity d i j]
    _ = sq d i * ∑ j, transition d i j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          field_simp [hsqj j]
    _ = sq d i := by rw [transition_row_sum d i, mul_one]

end
end RecognitionPhysics.Derivation.Constants.AlphaGenesis.FiniteBalanceKernel
