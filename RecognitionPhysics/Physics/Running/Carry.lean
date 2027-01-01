import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Physics.Running

open Finset

noncomputable section

theorem closedSumHas (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    HasSum (fun n : ℕ => q ^ (n + 1) / (n + 1)) (-Real.log (1 - q)) := by
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_nonneg h0]
  exact h1

theorem closedSum_pure_log (t : ℝ) (ht : 0 < t) :
    Real.log (1 / t) ≤ -Real.log (1 - Real.exp (-t)) ∧ -Real.log (1 - Real.exp (-t)) ≤ Real.log (1 / t) + t := by
  have h1 : Real.exp (-t) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -t < 0 by linarith)
    simpa using h
  have hpos : 0 < 1 - Real.exp (-t) := by linarith
  have hle : 1 - Real.exp (-t) ≤ t := by
    have h := Real.add_one_le_exp (-t)
    linarith
  have hp := Real.exp_pos (-t)
  have hge : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by
    have h := Real.add_one_le_exp t
    have he : Real.exp t * Real.exp (-t) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  have hinv : Real.log (1 / t) = -Real.log t := by
    rw [Real.log_div one_ne_zero ht.ne', Real.log_one, zero_sub]
  constructor
  · rw [hinv]
    have h := Real.log_le_log hpos hle
    linarith
  · have h2 : Real.log (t * Real.exp (-t)) ≤ Real.log (1 - Real.exp (-t)) :=
      Real.log_le_log (mul_pos ht hp) hge
    rw [Real.log_mul ht.ne' hp.ne', Real.log_exp] at h2
    rw [hinv]
    linarith

def share (q : ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, q ^ (n + 1) / (n + 1)

def carry (q : ℝ) (N₁ N₂ : ℕ) : ℝ := share q N₂ - share q N₁

theorem share_zero (q : ℝ) : share q 0 = 0 := by simp [share]

theorem carry_adds (q : ℝ) (N₁ N₂ N₃ : ℕ) : carry q N₁ N₂ + carry q N₂ N₃ = carry q N₁ N₃ := by
  unfold carry; ring

theorem carry_eq_sum (q : ℝ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    carry q N₁ N₂ = ∑ n ∈ Ico N₁ N₂, q ^ (n + 1) / (n + 1) := by
  unfold carry share
  rw [← Finset.sum_range_add_sum_Ico _ h]
  ring

theorem tele (g : ℕ → ℝ) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    ∑ n ∈ Ico N₁ N₂, (g (n + 1) - g n) = g N₂ - g N₁ := by
  induction N₂, h using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

theorem step_upper (n : ℕ) (hn : 1 ≤ n) : Real.log ((n : ℝ) + 1) - Real.log n ≤ 1 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← Real.log_div h1.ne' hn'.ne']
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / n by positivity)
  have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by rw [div_sub_one hn'.ne']; ring
  linarith

theorem step_lower (n : ℕ) (hn : 1 ≤ n) : 1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) by positivity)
  rw [Real.log_div hn'.ne' h1.ne'] at h
  have h2 : (n : ℝ) / ((n : ℝ) + 1) - 1 = -(1 / ((n : ℝ) + 1)) := by rw [div_sub_one h1.ne']; ring
  linarith

theorem carry_one_le {N₁ N₂ : ℕ} (h1 : 1 ≤ N₁) (h : N₁ ≤ N₂) :
    carry 1 N₁ N₂ ≤ Real.log N₂ - Real.log N₁ := by
  have ht := tele (fun n : ℕ => Real.log (n : ℝ)) h
  simp only at ht
  rw [carry_eq_sum 1 h, ← ht]
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : 1 ≤ n := le_trans h1 (Finset.mem_Ico.mp hn).1
  rw [one_pow]
  push_cast
  exact step_lower n hn1

theorem log_le_carry_one {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    Real.log ((N₂ : ℝ) + 1) - Real.log ((N₁ : ℝ) + 1) ≤ carry 1 N₁ N₂ := by
  have ht := tele (fun n : ℕ => Real.log ((n : ℝ) + 1)) h
  simp only at ht
  rw [carry_eq_sum 1 h, ← ht]
  apply Finset.sum_le_sum
  intro n _
  rw [one_pow]
  have hs := step_upper (n + 1) (by omega)
  push_cast at hs ⊢
  linarith

theorem carry_one_ratio {N₁ N₂ : ℕ} (h1 : 1 ≤ N₁) (h : N₁ ≤ N₂) :
    Real.log ((N₂ : ℝ) / N₁) - 1 / N₁ ≤ carry 1 N₁ N₂ ∧ carry 1 N₁ N₂ ≤ Real.log ((N₂ : ℝ) / N₁) := by
  have hN1 : (0 : ℝ) < N₁ := by exact_mod_cast h1
  have hN2 : (0 : ℝ) < N₂ := by exact_mod_cast (le_trans h1 h)
  have h12 : (N₁ : ℝ) ≤ N₂ := by exact_mod_cast h
  rw [Real.log_div hN2.ne' hN1.ne']
  refine ⟨?_, carry_one_le h1 h⟩
  have hlow := log_le_carry_one h
  have hs := step_upper N₁ h1
  have hmono : Real.log (N₂ : ℝ) ≤ Real.log ((N₂ : ℝ) + 1) := Real.log_le_log hN2 (by linarith)
  linarith

theorem carry_scaled {N₁ N₂ k : ℕ} (hk : 1 ≤ k) (h1 : 1 ≤ N₁) (h : N₁ ≤ N₂) :
    Real.log ((N₂ : ℝ) / N₁) - 1 / ((k : ℝ) * N₁) ≤ carry 1 (k * N₁) (k * N₂) ∧
      carry 1 (k * N₁) (k * N₂) ≤ Real.log ((N₂ : ℝ) / N₁) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hkN : 1 ≤ k * N₁ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hle : k * N₁ ≤ k * N₂ := Nat.mul_le_mul_left k h
  have hr := carry_one_ratio hkN hle
  have hratio : ((k * N₂ : ℕ) : ℝ) / ((k * N₁ : ℕ) : ℝ) = (N₂ : ℝ) / N₁ := by
    push_cast
    exact mul_div_mul_left _ _ hk'.ne'
  rw [hratio] at hr
  push_cast at hr
  exact hr

theorem carry_le_tail {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    carry q N₁ N₂ ≤ q ^ (N₁ + 1) / (((N₁ : ℝ) + 1) * (1 - q)) := by
  rw [carry_eq_sum q h]
  have hpos : (0 : ℝ) < (N₁ : ℝ) + 1 := by positivity
  have h1q : (0 : ℝ) < 1 - q := by linarith
  calc ∑ n ∈ Ico N₁ N₂, q ^ (n + 1) / ((n : ℝ) + 1)
      ≤ ∑ n ∈ Ico N₁ N₂, q ^ (n + 1) * (1 / ((N₁ : ℝ) + 1)) := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 : N₁ ≤ n := (Finset.mem_Ico.mp hn).1
        have hle : (N₁ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          have : (N₁ : ℝ) ≤ n := by exact_mod_cast hn1
          linarith
        have hd : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₁ : ℝ) + 1) := one_div_le_one_div_of_le hpos hle
        calc q ^ (n + 1) / ((n : ℝ) + 1) = q ^ (n + 1) * (1 / ((n : ℝ) + 1)) := by ring
          _ ≤ q ^ (n + 1) * (1 / ((N₁ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hd (pow_nonneg hq0 _)
    _ = q * (∑ n ∈ Ico N₁ N₂, q ^ n) * (1 / ((N₁ : ℝ) + 1)) := by
        rw [← Finset.sum_mul, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro n _
        ring
    _ ≤ q * (q ^ N₁ / (1 - q)) * (1 / ((N₁ : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq0 hq1) hq0
    _ = q ^ (N₁ + 1) / (((N₁ : ℝ) + 1) * (1 - q)) := by
        rw [pow_succ]
        field_simp

theorem carry_ge_full {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    q ^ N₂ * carry 1 N₁ N₂ ≤ carry q N₁ N₂ := by
  rw [carry_eq_sum q h, carry_eq_sum 1 h, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn2 : n + 1 ≤ N₂ := (Finset.mem_Ico.mp hn).2
  rw [one_pow]
  have hpow : q ^ N₂ ≤ q ^ (n + 1) := pow_le_pow_of_le_one hq0 hq1 hn2
  calc q ^ N₂ * (1 / ((n : ℝ) + 1)) ≤ q ^ (n + 1) * (1 / ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = q ^ (n + 1) / ((n : ℝ) + 1) := by ring

theorem share_le_whole {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    share q N ≤ -Real.log (1 - q) := by
  unfold share
  exact sum_le_hasSum (range N) (fun n _ => div_nonneg (pow_nonneg hq0 _) (by positivity))
    (closedSumHas q hq0 hq1)

theorem share_tendsto_whole {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (share q) Filter.atTop (nhds (-Real.log (1 - q))) := by
  have h := (closedSumHas q hq0 hq1).tendsto_sum_nat
  exact h

theorem share_le_pure_log {θ : ℝ} (hθ : 0 < θ) (N : ℕ) :
    share (Real.exp (-θ)) N ≤ Real.log (1 / θ) + θ := by
  have hq0 : 0 ≤ Real.exp (-θ) := (Real.exp_pos _).le
  have hq1 : Real.exp (-θ) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -θ < 0 by linarith)
    simpa using h
  exact le_trans (share_le_whole hq0 hq1 N) (closedSum_pure_log θ hθ).2

def readShare (θ : ℝ) (N : ℕ) : ℝ := -Real.log (1 - Real.exp (-(θ + 1 / N)))

theorem readShare_is_pure_log {θ : ℝ} (hθ : 0 ≤ θ) {N : ℕ} (hN : 1 ≤ N) :
    Real.log ((N : ℝ) / (1 + N * θ)) ≤ readShare θ N ∧
      readShare θ N ≤ Real.log ((N : ℝ) / (1 + N * θ)) + (θ + 1 / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ht : 0 < θ + 1 / (N : ℝ) := by positivity
  have hinv : 1 / (θ + 1 / (N : ℝ)) = (N : ℝ) / (1 + N * θ) := by
    field_simp
    ring
  have h := closedSum_pure_log (θ + 1 / N) ht
  rw [hinv] at h
  exact h

theorem readShare_restless {N : ℕ} (hN : 1 ≤ N) :
    Real.log N ≤ readShare 0 N ∧ readShare 0 N ≤ Real.log N + 1 / N := by
  have h := readShare_is_pure_log (le_refl (0 : ℝ)) hN
  simp only [mul_zero, add_zero, div_one, zero_add] at h
  exact h

theorem readShare_le_rest {θ : ℝ} (hθ : 0 < θ) {N : ℕ} (hN : 1 ≤ N) :
    readShare θ N ≤ Real.log (1 / θ) + (θ + 1 / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h := (readShare_is_pure_log hθ.le hN).2
  have hle : (N : ℝ) / (1 + N * θ) ≤ 1 / θ := by
    rw [div_le_div_iff₀ (by positivity) hθ]
    nlinarith
  have hpos : (0 : ℝ) < (N : ℝ) / (1 + N * θ) := by positivity
  have hl := Real.log_le_log hpos hle
  linarith

def read {T : Type} (S : Finset T) (c : ℝ) (b q : T → ℝ) (N : ℕ) : ℝ := c + ∑ t ∈ S, b t * share (q t) N

def ReadAcrossAStretch {T : Type} (S : Finset T) (count K : ℝ) (b q : T → ℝ) (stiffness : ℕ → ℝ) : Prop :=
  ∀ N, stiffness N = read S (count * K) b q N

theorem read_at_cell {T : Type} (S : Finset T) (c : ℝ) (b q : T → ℝ) : read S c b q 0 = c := by
  simp [read, share_zero]

theorem read_change {T : Type} (S : Finset T) (c : ℝ) (b q : T → ℝ) (N₁ N₂ : ℕ) :
    read S c b q N₂ - read S c b q N₁ = ∑ t ∈ S, b t * carry (q t) N₁ N₂ := by
  unfold read carry
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem count_is_read_across_no_stretch {T : Type} (S : Finset T) (count K : ℝ) (b q : T → ℝ) (stiffness : ℕ → ℝ)
    (h : ReadAcrossAStretch S count K b q stiffness) : stiffness 0 = count * K := by
  rw [h 0, read_at_cell]

theorem kept_combination {T ι : Type} (S : Finset T) (L : Finset ι) (w c : ι → ℝ) (b : ι → T → ℝ) (q : T → ℝ)
    (h : ∀ t ∈ S, ∑ i ∈ L, w i * b i t = 0) (N : ℕ) :
    ∑ i ∈ L, w i * read S (c i) (b i) q N = ∑ i ∈ L, w i * c i := by
  have hswap : ∑ i ∈ L, w i * (∑ t ∈ S, b i t * share (q t) N) =
      ∑ t ∈ S, (∑ i ∈ L, w i * b i t) * share (q t) N := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h0 : ∑ t ∈ S, (∑ i ∈ L, w i * b i t) * share (q t) N = 0 :=
    Finset.sum_eq_zero (fun t ht => by rw [h t ht, zero_mul])
  unfold read
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hswap, h0, add_zero]

def bridgeShare (q a : ℝ) : ℝ := -Real.log (1 - q) + Real.log (1 - q * Real.exp (-a))

theorem bridge_share_sum (q a : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) (ha : 0 ≤ a) :
    HasSum (fun n : ℕ => q ^ (n + 1) / (n + 1) * (1 - Real.exp (-a) ^ (n + 1))) (bridgeShare q a) := by
  have hea : Real.exp (-a) ≤ 1 := by
    have h := Real.exp_le_exp.mpr (show -a ≤ 0 by linarith)
    simpa using h
  have hq2 : 0 ≤ q * Real.exp (-a) := mul_nonneg h0 (Real.exp_pos _).le
  have hq3 : q * Real.exp (-a) < 1 := by
    calc q * Real.exp (-a) ≤ q * 1 := mul_le_mul_of_nonneg_left hea h0
      _ = q := mul_one q
      _ < 1 := h1
  have hA := closedSumHas q h0 h1
  have hB := closedSumHas (q * Real.exp (-a)) hq2 hq3
  have hC := hA.sub hB
  unfold bridgeShare
  convert hC using 1
  · funext n
    rw [mul_pow]
    ring
  · ring

theorem bridge_share_small (q a : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) (ha : 0 ≤ a) :
    0 ≤ bridgeShare q a ∧ bridgeShare q a ≤ q * a / (1 - q) := by
  have hea : Real.exp (-a) ≤ 1 := by
    have h := Real.exp_le_exp.mpr (show -a ≤ 0 by linarith)
    simpa using h
  have hea2 : 1 - a ≤ Real.exp (-a) := by
    have h := Real.add_one_le_exp (-a)
    linarith
  have hd : 0 < 1 - q := by linarith
  have hu : 1 - q ≤ 1 - q * Real.exp (-a) := by nlinarith
  have hupos : 0 < 1 - q * Real.exp (-a) := lt_of_lt_of_le hd hu
  have hlog : bridgeShare q a = Real.log ((1 - q * Real.exp (-a)) / (1 - q)) := by
    unfold bridgeShare
    rw [Real.log_div hupos.ne' hd.ne']
    ring
  rw [hlog]
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ hd]
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hupos hd)
    have h2 : (1 - q * Real.exp (-a)) / (1 - q) - 1 = q * (1 - Real.exp (-a)) / (1 - q) := by
      field_simp
      ring
    have h3 : q * (1 - Real.exp (-a)) / (1 - q) ≤ q * a / (1 - q) := by
      apply div_le_div_of_nonneg_right _ hd.le
      apply mul_le_mul_of_nonneg_left _ h0
      linarith
    linarith

theorem bridge_share_is_log (t a : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    |bridgeShare (Real.exp (-t)) a - Real.log (1 + a / t)| ≤ t + a := by
  have hta : 0 < t + a := by linarith
  obtain ⟨l1, u1⟩ := closedSum_pure_log t ht
  obtain ⟨l2, u2⟩ := closedSum_pure_log (t + a) hta
  have he : Real.exp (-t) * Real.exp (-a) = Real.exp (-(t + a)) := by rw [← Real.exp_add]; ring_nf
  have hl : Real.log (1 + a / t) = Real.log (1 / t) - Real.log (1 / (t + a)) := by
    rw [Real.log_div one_ne_zero ht.ne', Real.log_div one_ne_zero hta.ne']
    have : 1 + a / t = (t + a) / t := by field_simp
    rw [this, Real.log_div hta.ne' ht.ne']
    ring
  unfold bridgeShare
  rw [he, hl, abs_le]
  constructor <;> linarith

theorem bridge_reads_no_uniform_turn (q : ℝ) : bridgeShare q 0 = 0 := by
  unfold bridgeShare
  simp

theorem nondecoupling_is_a_quarter_F0 (T B : ℝ) (hT : 0 < T) (hB : 0 < B) (hTB : T ≠ B) :
    (T * Real.log T + B * Real.log B) / 2 -
        ((T ^ 2 * Real.log T - B ^ 2 * Real.log B) / (2 * (T - B)) - (T + B) / 4) =
      (T + B - 2 * T * B / (T - B) * Real.log (T / B)) / 4 := by
  have hd : T - B ≠ 0 := sub_ne_zero.mpr hTB
  rw [Real.log_div hT.ne' hB.ne']
  field_simp
  ring

theorem mean_u_log_u (T B : ℝ) (hT : 0 < T) (hB : 0 < B) (hTB : T ≠ B) :
    ∫ x in (0 : ℝ)..1, (x * T + (1 - x) * B) * Real.log (x * T + (1 - x) * B) =
      (T ^ 2 * Real.log T - B ^ 2 * Real.log B) / (2 * (T - B)) - (T + B) / 4 := by
  have hd : T - B ≠ 0 := sub_ne_zero.mpr hTB
  have hpos : ∀ x ∈ Set.uIcc (0 : ℝ) 1, 0 < x * T + (1 - x) * B := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    obtain ⟨h0, h1⟩ := hx
    rcases le_total T B with h | h
    · nlinarith
    · nlinarith
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => ((x * T + (1 - x) * B) * (x * T + (1 - x) * B) / 2 *
        Real.log (x * T + (1 - x) * B) - (x * T + (1 - x) * B) * (x * T + (1 - x) * B) / 4) / (T - B))
        ((x * T + (1 - x) * B) * Real.log (x * T + (1 - x) * B)) x := by
    intro x hx
    have hux := hpos x hx
    have hu : HasDerivAt (fun y : ℝ => y * T + (1 - y) * B) (T - B) x := by
      have h := ((hasDerivAt_id' x).mul_const T).add (((hasDerivAt_id' x).const_sub 1).mul_const B)
      convert h using 1
      ring
    have h1 := hu.mul hu
    have h2 := hu.log hux.ne'
    have h3 := (((h1.div_const 2).mul h2).sub (h1.div_const 4)).div_const (T - B)
    convert h3 using 1
    simp only [Pi.mul_apply]
    have hw : x * T + (1 - x) * B ≠ 0 := hux.ne'
    generalize Real.log (x * T + (1 - x) * B) = L
    generalize x * T + (1 - x) * B = w at hw ⊢
    field_simp
    ring
  have hcont : IntervalIntegrable (fun x : ℝ => (x * T + (1 - x) * B) * Real.log (x * T + (1 - x) * B))
      MeasureTheory.volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul (by fun_prop)
    apply ContinuousOn.log (by fun_prop)
    intro x hx
    exact (hpos x hx).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  have e1 : (1 : ℝ) * T + (1 - 1) * B = T := by ring
  have e0 : (0 : ℝ) * T + (1 - 0) * B = B := by ring
  rw [e1, e0]
  field_simp
  ring

theorem nondecoupling_from_whole_units (T B : ℝ) (hT : 0 < T) (hB : 0 < B) (hTB : T ≠ B) :
    (T * Real.log T + B * Real.log B) / 2 -
        ∫ x in (0 : ℝ)..1, (x * T + (1 - x) * B) * Real.log (x * T + (1 - x) * B) =
      (T + B - 2 * T * B / (T - B) * Real.log (T / B)) / 4 := by
  rw [mean_u_log_u T B hT hB hTB]
  exact nondecoupling_is_a_quarter_F0 T B hT hB hTB

def stiffnessAt (s0 b L : ℝ) : ℝ := s0 + b * L / (8 * Real.pi ^ 2)

def bodyLog (w s0 b L : ℝ) : ℝ := -(w / b) * Real.log (stiffnessAt s0 b L / s0)

theorem bodyLog_at_no_stretch (w s0 b : ℝ) (hs0 : s0 ≠ 0) : bodyLog w s0 b 0 = 0 := by
  unfold bodyLog stiffnessAt
  simp [div_self hs0]

theorem bodyLog_rate (w s0 b L : ℝ) (hb : b ≠ 0) (hs0 : 0 < s0) (hs : 0 < stiffnessAt s0 b L) :
    HasDerivAt (bodyLog w s0 b) (-(w / (8 * Real.pi ^ 2 * stiffnessAt s0 b L))) L := by
  have hpi : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  have h1 : HasDerivAt (fun L : ℝ => stiffnessAt s0 b L / s0) (b / (8 * Real.pi ^ 2) / s0) L := by
    have h0 : HasDerivAt (fun L : ℝ => s0 + b * L / (8 * Real.pi ^ 2)) (b * 1 / (8 * Real.pi ^ 2)) L :=
      (((hasDerivAt_id L).const_mul b).div_const (8 * Real.pi ^ 2)).const_add s0
    have h0' := h0.div_const s0
    simp only [mul_one] at h0'
    exact h0'
  have hne : stiffnessAt s0 b L / s0 ≠ 0 := (div_pos hs hs0).ne'
  have h2 := (h1.log hne).const_mul (-(w / b))
  unfold bodyLog
  convert h2 using 1
  field_simp

theorem body_number_power (w s0 b L : ℝ) (hs0 : 0 < s0) (hs : 0 < stiffnessAt s0 b L) :
    Real.exp (bodyLog w s0 b L) = (stiffnessAt s0 b L / s0) ^ (-(w / b)) := by
  unfold bodyLog
  rw [Real.rpow_def_of_pos (div_pos hs hs0), mul_comm]

theorem coloured_power : -((4 : ℝ) / (-(11 - 2 * 5 / 3))) = 12 / 23 ∧ -((4 : ℝ) / (-(11 - 2 * 4 / 3))) = 12 / 25 := by
  constructor <;> norm_num

end

end RecognitionPhysics.Physics.Running
