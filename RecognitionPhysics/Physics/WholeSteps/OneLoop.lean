import Mathlib

set_option autoImplicit false

namespace RecognitionPhysics.Physics.WholeSteps

open Finset

def WholeApart (x y : ℝ) : Prop := ∃ n : ℤ, x - y = n

theorem WholeApart.refl (x : ℝ) : WholeApart x x := ⟨0, by simp⟩

theorem WholeApart.symm {x y : ℝ} (h : WholeApart x y) : WholeApart y x := by
  obtain ⟨n, hn⟩ := h; exact ⟨-n, by push_cast; linarith⟩

theorem WholeApart.trans {x y z : ℝ} (h1 : WholeApart x y) (h2 : WholeApart y z) : WholeApart x z := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm⟩ := h2; exact ⟨n + m, by push_cast; linarith⟩

theorem WholeApart.add {x y x' y' : ℝ} (h1 : WholeApart x y) (h2 : WholeApart x' y') : WholeApart (x + x') (y + y') := by
  obtain ⟨n, hn⟩ := h1; obtain ⟨m, hm⟩ := h2; exact ⟨n + m, by push_cast; linarith⟩

theorem WholeApart.whole_iff {x : ℝ} : WholeApart x 0 ↔ ∃ n : ℤ, x = n := by
  simp [WholeApart]

def Carries (N : ℕ) (q : ℤ) (θ a γ : Fin (N + 1) → ℝ) : Prop :=
  ∀ j, WholeApart (γ j) (θ (j + 1) - θ j - q * a j)

theorem sum_shift {N : ℕ} (θ : Fin (N + 1) → ℝ) : ∑ j, θ (j + 1) = ∑ j, θ j :=
  Equiv.sum_comp (Equiv.addRight 1) θ

theorem carried_turn_whole {N : ℕ} (q : ℤ) (θ a γ : Fin (N + 1) → ℝ) (h : Carries N q θ a γ) :
    ∃ n : ℤ, ∑ j, γ j + q * ∑ j, a j = n := by
  choose n hn using h
  refine ⟨∑ j, n j, ?_⟩
  have h1 : ∑ j, (γ j - (θ (j + 1) - θ j - q * a j)) = ∑ j, (n j : ℝ) :=
    Finset.sum_congr rfl (fun j _ => hn j)
  have h2 : ∑ j, (γ j - (θ (j + 1) - θ j - q * a j)) = ∑ j, γ j + q * ∑ j, a j := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_shift, Finset.mul_sum]
    ring
  push_cast
  linarith

noncomputable def partialSum {N : ℕ} (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) => k.val < i.val), f k

theorem partialSum_zero {N : ℕ} (f : Fin (N + 1) → ℝ) : partialSum f 0 = 0 := by
  simp [partialSum]

theorem partialSum_succ {N : ℕ} (f : Fin (N + 1) → ℝ) (i : Fin (N + 1)) (hi : i ≠ Fin.last N) :
    partialSum f (i + 1) = partialSum f i + f i := by
  unfold partialSum
  rw [Fin.val_add_one, if_neg hi]
  have hs : Finset.univ.filter (fun k : Fin (N + 1) => k.val < i.val + 1)
      = insert i (Finset.univ.filter (fun k : Fin (N + 1) => k.val < i.val)) := by
    ext k; simp [Fin.ext_iff]; omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

theorem partialSum_last {N : ℕ} (f : Fin (N + 1) → ℝ) :
    partialSum f (Fin.last N) + f (Fin.last N) = ∑ k, f k := by
  unfold partialSum
  have hs : (Finset.univ : Finset (Fin (N + 1)))
      = insert (Fin.last N) (Finset.univ.filter (fun k : Fin (N + 1) => k.val < (Fin.last N).val)) := by
    ext k; have := k.isLt; simp [Fin.ext_iff]; omega
  conv_rhs => rw [hs]
  rw [Finset.sum_insert (by simp), add_comm]

theorem realizable_of_whole {N : ℕ} (q : ℤ) (a γ : Fin (N + 1) → ℝ) (h : ∃ n : ℤ, ∑ j, γ j + q * ∑ j, a j = n) :
    ∃ θ : Fin (N + 1) → ℝ, Carries N q θ a γ := by
  obtain ⟨n, hn⟩ := h
  let f : Fin (N + 1) → ℝ := fun j => γ j + q * a j
  have hT : ∑ k, f k = n := by
    simp only [f, Finset.sum_add_distrib, ← Finset.mul_sum]; exact hn
  refine ⟨partialSum f, fun j => ?_⟩
  by_cases hj : j = Fin.last N
  · subst hj
    refine ⟨n, ?_⟩
    rw [Fin.last_add_one, partialSum_zero]
    have := partialSum_last f
    simp only [f] at this hT ⊢
    linarith
  · refine ⟨0, ?_⟩
    rw [partialSum_succ f j hj]
    simp [f]

theorem carried_iff {N : ℕ} (q : ℤ) (a γ : Fin (N + 1) → ℝ) :
    (∃ θ, Carries N q θ a γ) ↔ ∃ n : ℤ, ∑ j, γ j + q * ∑ j, a j = n :=
  ⟨fun ⟨θ, h⟩ => carried_turn_whole q θ a γ h, realizable_of_whole q a γ⟩

def VanishesOnWhole (c : ℝ → ℝ) : Prop := ∀ x, c x = 0 ↔ ∃ n : ℤ, x = n

noncomputable def turnCost (x : ℝ) : ℝ := 1 - Real.cos (2 * Real.pi * x)

theorem turnCost_zero_iff : VanishesOnWhole turnCost := by
  intro x
  unfold turnCost
  rw [sub_eq_zero, eq_comm, Real.cos_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
    nlinarith [hn]
  · rintro ⟨n, rfl⟩; exact ⟨n, by ring⟩

theorem settled_threaded_whole {N : ℕ} (q : ℤ) (c : ℝ → ℝ) (hc : VanishesOnWhole c) (θ a γ : Fin (N + 1) → ℝ)
    (h : Carries N q θ a γ) (hs : ∀ j, c (γ j) = 0) : ∃ n : ℤ, q * ∑ j, a j = n := by
  obtain ⟨n, hn⟩ := carried_turn_whole q θ a γ h
  have hg : ∀ j, ∃ m : ℤ, γ j = m := fun j => (hc _).mp (hs j)
  choose m hm using hg
  refine ⟨n - ∑ j, m j, ?_⟩
  have : ∑ j, γ j = ∑ j, (m j : ℝ) := Finset.sum_congr rfl (fun j _ => hm j)
  push_cast
  linarith

theorem settled_threaded_steps {N : ℕ} (q : ℤ) (hq : q ≠ 0) (c : ℝ → ℝ) (hc : VanishesOnWhole c)
    (θ a γ : Fin (N + 1) → ℝ) (h : Carries N q θ a γ) (hs : ∀ j, c (γ j) = 0) :
    ∃ n : ℤ, ∑ j, a j = n / q := by
  obtain ⟨n, hn⟩ := settled_threaded_whole q c hc θ a γ h hs
  refine ⟨n, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [eq_div_iff hq']; linarith

theorem settled_ring_exists {N : ℕ} (q : ℤ) (hq : q ≠ 0) (n : ℤ) :
    ∃ θ : Fin (N + 1) → ℝ, Carries N q θ (fun _ => (n : ℝ) / q / (N + 1)) (fun _ => 0) := by
  apply realizable_of_whole
  refine ⟨n, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hN : (N + 1 : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add]
  push_cast
  field_simp

theorem pair_carries {N : ℕ} (q₁ q₂ : ℤ) (θ₁ θ₂ a γ₁ γ₂ : Fin (N + 1) → ℝ) (h₁ : Carries N q₁ θ₁ a γ₁)
    (h₂ : Carries N q₂ θ₂ a γ₂) :
    Carries N (q₁ + q₂) (fun j => θ₁ j + θ₂ j) a (fun j => γ₁ j + γ₂ j) := by
  intro j
  have := (h₁ j).add (h₂ j)
  obtain ⟨n, hn⟩ := this
  exact ⟨n, by push_cast; linarith⟩

theorem paired_half_steps {N : ℕ} (c : ℝ → ℝ) (hc : VanishesOnWhole c) (θ₁ θ₂ a γ₁ γ₂ : Fin (N + 1) → ℝ)
    (h₁ : Carries N 1 θ₁ a γ₁) (h₂ : Carries N 1 θ₂ a γ₂) (hpair : ∀ j, c (γ₁ j + γ₂ j) = 0) :
    ∃ n : ℤ, ∑ j, a j = n / 2 := by
  have hp := pair_carries 1 1 θ₁ θ₂ a γ₁ γ₂ h₁ h₂
  obtain ⟨n, hn⟩ := settled_threaded_steps (1 + 1) (by norm_num) c hc _ a _ hp hpair
  exact ⟨n, by rw [hn]; norm_num⟩

theorem drop_turns_at_push (q : ℤ) (θL θR a φL φR γ : ℕ → ℝ)
    (hγ : ∀ t, WholeApart (γ t) (θR t - θL t - q * a t))
    (hL : ∀ t, WholeApart (θL (t + 1) - θL t) (q * φL t))
    (hR : ∀ t, WholeApart (θR (t + 1) - θR t) (q * φR t))
    (ha : ∀ t, a (t + 1) = a t) (t : ℕ) :
    WholeApart (γ (t + 1)) (γ t - q * (φL t - φR t)) := by
  obtain ⟨n1, h1⟩ := hγ (t + 1)
  obtain ⟨n2, h2⟩ := hγ t
  obtain ⟨n3, h3⟩ := hL t
  obtain ⟨n4, h4⟩ := hR t
  refine ⟨n1 - n2 + n4 - n3, ?_⟩
  rw [ha t] at h1
  push_cast
  linarith

theorem stretch_is_a_loop (q : ℤ) (θL θR a φL φR γ : ℕ → ℝ)
    (hγ : ∀ t, WholeApart (γ t) (θR t - θL t - q * a t))
    (hL : ∀ t, WholeApart (θL (t + 1) - θL t) (q * φL t))
    (hR : ∀ t, WholeApart (θR (t + 1) - θR t) (q * φR t)) (t : ℕ) :
    Carries 3 q ![θL t, θR t, θR (t + 1), θL (t + 1)] ![a t, φR t, -a (t + 1), -φL t] ![γ t, 0, -γ (t + 1), 0] := by
  intro j
  fin_cases j
  · simpa using hγ t
  · obtain ⟨n, hn⟩ := hR t
    exact ⟨-n, by simp; linarith⟩
  · obtain ⟨n, hn⟩ := hγ (t + 1)
    exact ⟨-n, by simp; linarith⟩
  · obtain ⟨n, hn⟩ := hL t
    exact ⟨n, by simp; linarith⟩

theorem drop_turns_steady (q : ℤ) (V : ℝ) (θL θR a φL φR γ : ℕ → ℝ)
    (hγ : ∀ t, WholeApart (γ t) (θR t - θL t - q * a t))
    (hL : ∀ t, WholeApart (θL (t + 1) - θL t) (q * φL t))
    (hR : ∀ t, WholeApart (θR (t + 1) - θR t) (q * φR t))
    (ha : ∀ t, a (t + 1) = a t) (hV : ∀ t, φL t - φR t = V) (t : ℕ) :
    WholeApart (γ t) (γ 0 - q * V * t) := by
  induction t with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    have hs := drop_turns_at_push q θL θR a φL φR γ hγ hL hR ha k
    rw [hV k] at hs
    obtain ⟨n, hn⟩ := hs
    obtain ⟨m, hm⟩ := ih
    exact ⟨n + m, by push_cast; linarith⟩

theorem drop_turns_from_settling (q : ℤ) (V : ℝ) (c : ℝ → ℝ) (hc : VanishesOnWhole c) (θL θR a φL φR γ : ℕ → ℝ)
    (hγ : ∀ t, WholeApart (γ t) (θR t - θL t - q * a t))
    (hL : ∀ t, c (θL (t + 1) - θL t - q * φL t) = 0)
    (hR : ∀ t, c (θR (t + 1) - θR t - q * φR t) = 0)
    (ha : ∀ t, a (t + 1) = a t) (hV : ∀ t, φL t - φR t = V) (t : ℕ) :
    WholeApart (γ t) (γ 0 - q * V * t) := by
  have conv : ∀ (θ φ : ℕ → ℝ), (∀ t, c (θ (t + 1) - θ t - q * φ t) = 0) →
      ∀ t, WholeApart (θ (t + 1) - θ t) (q * φ t) := by
    intro θ φ h t
    obtain ⟨n, hn⟩ := (hc _).mp (h t)
    exact ⟨n, by linarith⟩
  exact drop_turns_steady q V θL θR a φL φR γ hγ (conv θL φL hL) (conv θR φR hR) ha hV t

theorem locked_push_steps (q : ℤ) (hq : q ≠ 0) (V : ℝ) (P : ℕ) (hP : 0 < P) (θL θR a φL φR γ : ℕ → ℝ)
    (hγ : ∀ t, WholeApart (γ t) (θR t - θL t - q * a t))
    (hL : ∀ t, WholeApart (θL (t + 1) - θL t) (q * φL t))
    (hR : ∀ t, WholeApart (θR (t + 1) - θR t) (q * φR t))
    (ha : ∀ t, a (t + 1) = a t) (hV : ∀ t, φL t - φR t = V) (hlock : WholeApart (γ P) (γ 0)) :
    ∃ n : ℤ, V = n / (q * P) := by
  obtain ⟨m, hm⟩ := drop_turns_steady q V θL θR a φL φR γ hγ hL hR ha hV P
  obtain ⟨k, hk⟩ := hlock
  refine ⟨m - k, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [eq_div_iff (mul_ne_zero hq' hP')]
  push_cast
  linarith

theorem ring_drops_on_slots {N : ℕ} (q : ℤ) (Φ g : ℝ) (θ : Fin (N + 1) → ℝ)
    (h : Carries N q θ (fun _ => Φ / (N + 1)) (fun _ => g)) :
    ∃ m : ℤ, g = (m - q * Φ) / (N + 1) := by
  obtain ⟨n, hn⟩ := carried_turn_whole q θ _ _ h
  refine ⟨n, ?_⟩
  have hN : (N + 1 : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hn
  push_cast at hn
  rw [eq_div_iff hN]
  field_simp at hn
  linarith

theorem uniform_ring_carries {N : ℕ} (q : ℤ) (Φ : ℝ) (m : ℤ) :
    ∃ θ : Fin (N + 1) → ℝ, Carries N q θ (fun _ => Φ / (N + 1)) (fun _ => (m - q * Φ) / (N + 1)) := by
  apply realizable_of_whole
  refine ⟨m, ?_⟩
  have hN : (N + 1 : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

def PlaceReadsDrop (ℓ : ℝ) (place drop : ℝ) : Prop := 0 < ℓ ∧ place = ℓ * drop

theorem one_body_crosses (q : ℤ) (hq : q ≠ 0) (ℓ y₀ Φ : ℝ) (hℓ : 0 < ℓ) :
    ∃! m : ℤ, y₀ < ℓ * (m - q * Φ) ∧ ℓ * (m - q * (Φ + 1 / q)) ≤ y₀ := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hstep : ∀ m : ℝ, ℓ * (m - q * (Φ + 1 / q)) = ℓ * (m - q * Φ) - ℓ := by
    intro m; field_simp; ring
  set x : ℝ := y₀ / ℓ + q * Φ with hx
  have key : ∀ m : ℤ, (y₀ < ℓ * (m - q * Φ) ∧ ℓ * (m - q * (Φ + 1 / q)) ≤ y₀) ↔ ((m : ℝ) - 1 ≤ x ∧ x < m) := by
    intro m
    rw [hstep]
    have e1 : y₀ = ℓ * (y₀ / ℓ) := by field_simp
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hc; push_neg at hc
        have : ℓ * (m - q * Φ) - ℓ > y₀ := by
          rw [hx] at hc
          nlinarith
        linarith
      · by_contra hc; push_neg at hc
        have : ℓ * (m - q * Φ) ≤ y₀ := by
          rw [hx] at hc
          nlinarith
        linarith
    · rintro ⟨h1, h2⟩
      rw [hx] at h1 h2
      constructor <;> nlinarith
  refine ⟨⌊x⌋ + 1, (key _).mpr ?_, ?_⟩
  · push_cast
    exact ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  · intro m hm
    rw [key] at hm
    have : ⌊x⌋ = m - 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hm.1, hm.2]
    omega

theorem sheet_conductance_step (q : ℤ) (ν : ℕ) :
    ((ν : ℝ) * q) / (1 / (q : ℝ)) = ((ν * q ^ 2 : ℤ) : ℝ) := by
  rw [one_div, div_inv_eq_mul]
  push_cast
  ring

section Winding

variable {L : ℕ} [NeZero L]

def plaq (u0 u1 : ZMod L → ZMod L → ℝ) (i j : ZMod L) : ℝ :=
  u0 i j + u1 (i + 1) j - u0 i (j + 1) - u1 i j

noncomputable def prin (x : ℝ) : ℝ := x - round x

noncomputable def winding (u0 u1 : ZMod L → ZMod L → ℝ) : ℝ := ∑ i, ∑ j, prin (plaq u0 u1 i j)

theorem plaq_sum_zero (u0 u1 : ZMod L → ZMod L → ℝ) : ∑ i, ∑ j, plaq u0 u1 i j = 0 := by
  unfold plaq
  have e1 : ∑ i : ZMod L, ∑ j : ZMod L, u1 (i + 1) j = ∑ i, ∑ j, u1 i j :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun i => ∑ j, u1 i j)
  have e2 : ∑ i : ZMod L, ∑ j : ZMod L, u0 i (j + 1) = ∑ i, ∑ j, u0 i j :=
    Finset.sum_congr rfl (fun i _ => Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) (fun j => u0 i j))
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [e1, e2]
  ring

theorem winding_whole (u0 u1 : ZMod L → ZMod L → ℝ) :
    winding u0 u1 = ((-∑ i, ∑ j, round (plaq u0 u1 i j) : ℤ) : ℝ) := by
  unfold winding prin
  have h0 := plaq_sum_zero u0 u1
  simp only [Finset.sum_sub_distrib]
  push_cast
  linarith

theorem winding_redrawing_blind (u0 u1 : ZMod L → ZMod L → ℝ) (χ : ZMod L → ZMod L → ℝ) :
    winding (fun i j => u0 i j + χ (i + 1) j - χ i j) (fun i j => u1 i j + χ i (j + 1) - χ i j) = winding u0 u1 := by
  unfold winding
  congr 1; funext i; congr 1; funext j
  congr 1
  unfold plaq
  ring

theorem winding_blind_to_whole_turns (u0 u1 : ZMod L → ZMod L → ℝ) (n0 n1 : ZMod L → ZMod L → ℤ) :
    winding (fun i j => u0 i j + n0 i j) (fun i j => u1 i j + n1 i j) = winding u0 u1 := by
  unfold winding
  congr 1; funext i; congr 1; funext j
  unfold prin plaq
  have : (u0 i j + n0 i j + (u1 (i + 1) j + n1 (i + 1) j) - (u0 i (j + 1) + n0 i (j + 1)) - (u1 i j + n1 i j))
      = (u0 i j + u1 (i + 1) j - u0 i (j + 1) - u1 i j) + ((n0 i j + n1 (i + 1) j - n0 i (j + 1) - n1 i j : ℤ) : ℝ) := by
    push_cast; ring
  rw [this, round_add_intCast]
  push_cast
  ring

def Gapped (δ : ℝ) (u0 u1 : ZMod L → ZMod L → ℝ) : Prop := ∀ i j, |prin (plaq u0 u1 i j)| ≤ 1 / 2 - δ

theorem round_eq_of_close {x y δ : ℝ} (hx : |x - round x| ≤ 1 / 2 - δ) (hy : |y - round y| ≤ 1 / 2 - δ)
    (hxy : |y - x| < 2 * δ) : round y = round x := by
  have h : |((round y - round x : ℤ) : ℝ)| < 1 := by
    push_cast
    calc |(round y : ℝ) - round x| = |(x - round x) - (y - round y) + (y - x)| := by ring_nf
      _ ≤ |(x - round x) - (y - round y)| + |y - x| := abs_add_le _ _
      _ ≤ |x - round x| + |y - round y| + |y - x| := by gcongr; exact abs_sub _ _
      _ < 1 := by linarith
  have h' : |round y - round x| < 1 := by exact_mod_cast h
  have := Int.abs_lt_one_iff.mp h'
  omega

theorem winding_kept_small_change (δ : ℝ) (u0 u1 v0 v1 : ZMod L → ZMod L → ℝ) (hu : Gapped δ u0 u1) (hv : Gapped δ v0 v1)
    (hmove : ∀ i j, |plaq v0 v1 i j - plaq u0 u1 i j| < 2 * δ) : winding v0 v1 = winding u0 u1 := by
  rw [winding_whole, winding_whole]
  have : ∀ i j, round (plaq v0 v1 i j) = round (plaq u0 u1 i j) := fun i j =>
    round_eq_of_close (hu i j) (hv i j) (hmove i j)
  simp only [this]

theorem winding_kept_along (δ : ℝ) (U0 U1 : ℕ → ZMod L → ZMod L → ℝ) (hgap : ∀ s, Gapped δ (U0 s) (U1 s))
    (hstep : ∀ s i j, |plaq (U0 (s + 1)) (U1 (s + 1)) i j - plaq (U0 s) (U1 s) i j| < 2 * δ) (s : ℕ) :
    winding (U0 s) (U1 s) = winding (U0 0) (U1 0) := by
  induction s with
  | zero => rfl
  | succ k ih => rw [winding_kept_small_change δ _ _ _ _ (hgap k) (hgap (k + 1)) (hstep k), ih]

end Winding

theorem whole_steps (q : ℤ) (hq : q ≠ 0) :
    (∀ (N : ℕ) (c : ℝ → ℝ), VanishesOnWhole c → ∀ θ a γ : Fin (N + 1) → ℝ, Carries N q θ a γ → (∀ j, c (γ j) = 0) →
        ∃ n : ℤ, ∑ j, a j = n / q) ∧
    (∀ (N : ℕ) (Φ g : ℝ) (θ : Fin (N + 1) → ℝ), Carries N q θ (fun _ => Φ / (N + 1)) (fun _ => g) →
        ∃ m : ℤ, g = (m - q * Φ) / (N + 1)) ∧
    (∀ ℓ y₀ Φ : ℝ, 0 < ℓ → ∃! m : ℤ, y₀ < ℓ * (m - q * Φ) ∧ ℓ * (m - q * (Φ + 1 / q)) ≤ y₀) ∧
    (∀ (V : ℝ) (θL θR a φL φR γ : ℕ → ℝ), (∀ t, WholeApart (γ t) (θR t - θL t - q * a t)) →
        (∀ t, WholeApart (θL (t + 1) - θL t) (q * φL t)) → (∀ t, WholeApart (θR (t + 1) - θR t) (q * φR t)) →
        (∀ t, a (t + 1) = a t) → (∀ t, φL t - φR t = V) → ∀ t : ℕ, WholeApart (γ t) (γ 0 - q * V * t)) :=
  ⟨fun _ c hc θ a γ h hs => settled_threaded_steps q hq c hc θ a γ h hs,
   fun _ Φ g θ h => ring_drops_on_slots q Φ g θ h,
   fun ℓ y₀ Φ hℓ => one_body_crosses q hq ℓ y₀ Φ hℓ,
   fun V θL θR a φL φR γ hγ hL hR ha hV t => drop_turns_steady q V θL θR a φL φR γ hγ hL hR ha hV t⟩

end RecognitionPhysics.Physics.WholeSteps
