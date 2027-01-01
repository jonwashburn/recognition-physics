import Mathlib

namespace RecognitionPhysics
namespace Gravity
namespace SevenGaps
namespace CompactSourcePZero

open MvPolynomial
open Finsupp (weight weight_apply weight_single_index)

noncomputable section

variable {σ : Type*}

theorem weight_add_w (ω₁ ω₂ : σ → ℤ) (m : σ →₀ ℕ) :
    weight (ω₁ + ω₂) m = weight ω₁ m + weight ω₂ m := by
  simp only [weight_apply, Pi.add_apply, smul_add]
  exact Finsupp.sum_add

theorem weight_neg_w (ω : σ → ℤ) (m : σ →₀ ℕ) : weight (-ω) m = -weight ω m := by
  simp only [weight_apply, Pi.neg_apply, smul_neg]
  exact Finsupp.sum_neg

def tw (ω : σ → ℤ) (F : MvPolynomial σ ℝ) : ℤ :=
  if h : F.support.Nonempty then F.support.sup' h (fun m => weight ω m) else 0

def topForm (ω : σ → ℤ) (F : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  weightedHomogeneousComponent ω (tw ω F) F

theorem coeff_topForm (ω : σ → ℤ) (F : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    coeff m (topForm ω F) = if weight ω m = tw ω F then coeff m F else 0 := by
  unfold topForm
  rw [coeff_weightedHomogeneousComponent]

theorem weight_le_tw {ω : σ → ℤ} {F : MvPolynomial σ ℝ} {m : σ →₀ ℕ} (hm : m ∈ F.support) :
    weight ω m ≤ tw ω F := by
  unfold tw
  rw [dif_pos ⟨m, hm⟩]
  exact Finset.le_sup' (fun m => weight ω m) hm

theorem exists_tw {ω : σ → ℤ} {F : MvPolynomial σ ℝ} (hF : F ≠ 0) :
    ∃ m ∈ F.support, weight ω m = tw ω F := by
  have h : F.support.Nonempty := Finsupp.support_nonempty_iff.mpr hF
  unfold tw
  rw [dif_pos h]
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup' h (fun m => weight ω m)
  exact ⟨m, hm, he.symm⟩

theorem tw_le_of {ω : σ → ℤ} {F : MvPolynomial σ ℝ} {a : ℤ} (hF : F ≠ 0)
    (h : ∀ m ∈ F.support, weight ω m ≤ a) : tw ω F ≤ a := by
  obtain ⟨m, hm, he⟩ := exists_tw (ω := ω) hF
  rw [← he]
  exact h m hm

theorem coeff_eq_zero_of_lt {ω : σ → ℤ} {F : MvPolynomial σ ℝ} {m : σ →₀ ℕ}
    (h : tw ω F < weight ω m) : coeff m F = 0 := by
  by_contra hc
  exact absurd (weight_le_tw (ω := ω) (mem_support_iff.mpr hc)) (not_le.mpr h)

theorem topForm_ne_zero {ω : σ → ℤ} {F : MvPolynomial σ ℝ} (hF : F ≠ 0) : topForm ω F ≠ 0 := by
  obtain ⟨m, hm, he⟩ := exists_tw (ω := ω) hF
  intro h0
  have := congrArg (coeff m) h0
  rw [coeff_topForm, if_pos he, coeff_zero] at this
  exact (mem_support_iff.mp hm) this

theorem isWeightedHomogeneous_topForm (ω : σ → ℤ) (F : MvPolynomial σ ℝ) :
    IsWeightedHomogeneous ω (topForm ω F) (tw ω F) :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem mem_support_topForm {ω : σ → ℤ} {F : MvPolynomial σ ℝ} {m : σ →₀ ℕ} :
    m ∈ (topForm ω F).support ↔ m ∈ F.support ∧ weight ω m = tw ω F := by
  rw [mem_support_iff, mem_support_iff, coeff_topForm]
  constructor
  · intro h
    split_ifs at h with hw
    · exact ⟨h, hw⟩
    · exact absurd rfl h
  · rintro ⟨h, hw⟩
    rwa [if_pos hw]

theorem coeff_mul_top {ω : σ → ℤ} {F G : MvPolynomial σ ℝ} (m : σ →₀ ℕ)
    (hm : weight ω m = tw ω F + tw ω G) :
    coeff m (F * G) = coeff m (topForm ω F * topForm ω G) := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_topForm, coeff_topForm]
  have hw : weight ω p.1 + weight ω p.2 = tw ω F + tw ω G := by
    rw [← map_add, hp, hm]
  by_cases h1 : weight ω p.1 = tw ω F
  · have h2 : weight ω p.2 = tw ω G := by linarith
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1, zero_mul]
    rcases lt_or_gt_of_ne h1 with h | h
    · have h' : tw ω G < weight ω p.2 := by linarith
      rw [coeff_eq_zero_of_lt h', mul_zero]
    · rw [coeff_eq_zero_of_lt h, zero_mul]

theorem coeff_mul_eq_zero_of_gt {ω : σ → ℤ} {F G : MvPolynomial σ ℝ} (m : σ →₀ ℕ)
    (hm : tw ω F + tw ω G < weight ω m) : coeff m (F * G) = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  have hw : weight ω p.1 + weight ω p.2 = weight ω m := by rw [← map_add, hp]
  by_cases h1 : tw ω F < weight ω p.1
  · rw [coeff_eq_zero_of_lt h1, zero_mul]
  · have h' : tw ω G < weight ω p.2 := by push_neg at h1; linarith
    rw [coeff_eq_zero_of_lt h', mul_zero]

theorem tw_mul {ω : σ → ℤ} {F G : MvPolynomial σ ℝ} (hF : F ≠ 0) (hG : G ≠ 0) :
    tw ω (F * G) = tw ω F + tw ω G := by
  have hP : topForm ω F * topForm ω G ≠ 0 :=
    mul_ne_zero (topForm_ne_zero hF) (topForm_ne_zero hG)
  obtain ⟨m, hm⟩ := Finsupp.ne_iff.mp hP
  have hhom := (isWeightedHomogeneous_topForm ω F).mul (isWeightedHomogeneous_topForm ω G)
  have hmw : weight ω m = tw ω F + tw ω G := hhom hm
  have hFG : F * G ≠ 0 := mul_ne_zero hF hG
  apply le_antisymm
  · apply tw_le_of hFG
    intro p hp
    by_contra h
    push_neg at h
    exact (mem_support_iff.mp hp) (coeff_mul_eq_zero_of_gt p h)
  · rw [← hmw]
    apply weight_le_tw
    rw [mem_support_iff, coeff_mul_top m hmw]
    exact hm

theorem topForm_mul {ω : σ → ℤ} {F G : MvPolynomial σ ℝ} (hF : F ≠ 0) (hG : G ≠ 0) :
    topForm ω (F * G) = topForm ω F * topForm ω G := by
  ext m
  rw [coeff_topForm, tw_mul hF hG]
  split_ifs with h
  · exact coeff_mul_top m h
  · exact (((isWeightedHomogeneous_topForm ω F).mul
      (isWeightedHomogeneous_topForm ω G)).coeff_eq_zero m h).symm

theorem tw_add_le (ω₁ ω₂ : σ → ℤ) {F : MvPolynomial σ ℝ} (hF : F ≠ 0) :
    tw (ω₁ + ω₂) F ≤ tw ω₁ F + tw ω₂ F := by
  apply tw_le_of hF
  intro m hm
  rw [weight_add_w]
  exact add_le_add (weight_le_tw hm) (weight_le_tw hm)

theorem tw_add_of_mul {ω₁ ω₂ : σ → ℤ} {G H : MvPolynomial σ ℝ} (hG : G ≠ 0) (hH : H ≠ 0)
    (h : tw (ω₁ + ω₂) (G * H) = tw ω₁ (G * H) + tw ω₂ (G * H)) :
    tw (ω₁ + ω₂) G = tw ω₁ G + tw ω₂ G := by
  rw [tw_mul hG hH, tw_mul hG hH, tw_mul hG hH] at h
  have h1 := tw_add_le ω₁ ω₂ hG
  have h2 := tw_add_le ω₁ ω₂ hH
  linarith

theorem tw_topForm_of_meet {ω₁ ω₂ : σ → ℤ} {G : MvPolynomial σ ℝ} (hG : G ≠ 0)
    (h : tw (ω₁ + ω₂) G = tw ω₁ G + tw ω₂ G) : tw ω₂ (topForm ω₁ G) = tw ω₂ G := by
  obtain ⟨m0, hm0, he⟩ := exists_tw (ω := ω₁ + ω₂) hG
  have h1 : weight ω₁ m0 ≤ tw ω₁ G := weight_le_tw hm0
  have h2 : weight ω₂ m0 ≤ tw ω₂ G := weight_le_tw hm0
  rw [weight_add_w] at he
  have e1 : weight ω₁ m0 = tw ω₁ G := by linarith
  have e2 : weight ω₂ m0 = tw ω₂ G := by linarith
  apply le_antisymm
  · apply tw_le_of (topForm_ne_zero hG)
    intro m hm
    exact weight_le_tw (mem_support_topForm.mp hm).1
  · rw [← e2]
    exact weight_le_tw (mem_support_topForm.mpr ⟨hm0, e1⟩)

theorem topForm_comm {ω₁ ω₂ : σ → ℤ} {G : MvPolynomial σ ℝ} (hG : G ≠ 0)
    (h : tw (ω₁ + ω₂) G = tw ω₁ G + tw ω₂ G) :
    topForm ω₂ (topForm ω₁ G) = topForm ω₁ (topForm ω₂ G) := by
  have h' : tw (ω₂ + ω₁) G = tw ω₂ G + tw ω₁ G := by rw [add_comm ω₂, h, add_comm]
  have t1 := tw_topForm_of_meet hG h
  have t2 := tw_topForm_of_meet hG h'
  ext m
  rw [coeff_topForm, coeff_topForm, coeff_topForm, coeff_topForm, t1, t2]
  by_cases a : weight ω₁ m = tw ω₁ G <;> by_cases b : weight ω₂ m = tw ω₂ G <;> simp [a, b]

def IsTerm (F : MvPolynomial σ ℝ) : Prop := ∃ m c, c ≠ 0 ∧ F = monomial m c

theorem tw_monomial (ω : σ → ℤ) (m : σ →₀ ℕ) {c : ℝ} (hc : c ≠ 0) :
    tw ω (monomial m c) = weight ω m := by
  classical
  have h0 : monomial m c ≠ 0 := by rwa [Ne, monomial_eq_zero]
  apply le_antisymm
  · apply tw_le_of h0
    intro p hp
    rw [support_monomial, if_neg hc, Finset.mem_singleton] at hp
    rw [hp]
  · apply weight_le_tw
    rw [support_monomial, if_neg hc]
    exact Finset.mem_singleton_self m

theorem topForm_monomial (ω : σ → ℤ) (m : σ →₀ ℕ) {c : ℝ} (hc : c ≠ 0) :
    topForm ω (monomial m c) = monomial m c := by
  classical
  ext p
  rw [coeff_topForm, tw_monomial ω m hc, coeff_monomial]
  by_cases h : m = p
  · subst h; simp
  · simp [h]

theorem IsTerm.topForm_eq {F : MvPolynomial σ ℝ} (hF : IsTerm F) (ω : σ → ℤ) :
    topForm ω F = F := by
  obtain ⟨m, c, hc, rfl⟩ := hF
  exact topForm_monomial ω m hc

theorem IsTerm.mul {F G : MvPolynomial σ ℝ} (hF : IsTerm F) (hG : IsTerm G) : IsTerm (F * G) := by
  obtain ⟨m, c, hc, rfl⟩ := hF
  obtain ⟨n, d, hd, rfl⟩ := hG
  exact ⟨m + n, c * d, mul_ne_zero hc hd, by rw [monomial_mul]⟩

theorem IsTerm.ne_zero {F : MvPolynomial σ ℝ} (hF : IsTerm F) : F ≠ 0 := by
  obtain ⟨m, c, hc, rfl⟩ := hF
  rwa [Ne, monomial_eq_zero]

theorem not_isTerm_of_two {F : MvPolynomial σ ℝ} {m₁ m₂ : σ →₀ ℕ} (hne : m₁ ≠ m₂)
    (h₁ : coeff m₁ F ≠ 0) (h₂ : coeff m₂ F ≠ 0) : ¬ IsTerm F := by
  classical
  rintro ⟨m, c, hc, rfl⟩
  rw [coeff_monomial] at h₁ h₂
  split_ifs at h₁ h₂ with e₁ e₂
  · exact hne (e₁.symm.trans e₂)
  · exact h₂ rfl
  · exact h₁ rfl
  · exact h₁ rfl

def wid (l : σ → ℤ) (F : MvPolynomial σ ℝ) : ℤ := tw l F + tw (-l) F

theorem wid_nonneg (l : σ → ℤ) {F : MvPolynomial σ ℝ} (hF : F ≠ 0) : 0 ≤ wid l F := by
  obtain ⟨m, hm, _⟩ := exists_tw (ω := l) hF
  have h1 := weight_le_tw (ω := l) hm
  have h2 := weight_le_tw (ω := -l) hm
  rw [weight_neg_w] at h2
  unfold wid
  linarith

theorem wid_mul (l : σ → ℤ) {F G : MvPolynomial σ ℝ} (hF : F ≠ 0) (hG : G ≠ 0) :
    wid l (F * G) = wid l F + wid l G := by
  unfold wid
  rw [tw_mul hF hG, tw_mul hF hG]
  ring

theorem weight_of_wid_zero {l : σ → ℤ} {F : MvPolynomial σ ℝ} (h : wid l F = 0) {m : σ →₀ ℕ}
    (hm : m ∈ F.support) : weight l m = tw l F := by
  have h1 := weight_le_tw (ω := l) hm
  have h2 := weight_le_tw (ω := -l) hm
  rw [weight_neg_w] at h2
  unfold wid at h
  linarith

theorem topForm_of_wid_zero {l : σ → ℤ} {F : MvPolynomial σ ℝ} (h : wid l F = 0) :
    topForm l F = F := by
  ext m
  rw [coeff_topForm]
  split_ifs with hw
  · rfl
  · by_contra hc
    exact hw (weight_of_wid_zero h (mem_support_iff.mpr (Ne.symm hc)))

theorem wid_neg (l : σ → ℤ) (F : MvPolynomial σ ℝ) : wid (-l) F = wid l F := by
  unfold wid
  rw [neg_neg, add_comm]

theorem eq_add_of_wid_one {l : σ → ℤ} {F : MvPolynomial σ ℝ} (h : wid l F = 1) :
    F = topForm l F + topForm (-l) F := by
  ext m
  rw [coeff_add, coeff_topForm, coeff_topForm, weight_neg_w]
  by_cases hm : m ∈ F.support
  · have h1 := weight_le_tw (ω := l) hm
    have h2 := weight_le_tw (ω := -l) hm
    rw [weight_neg_w] at h2
    unfold wid at h
    by_cases a : weight l m = tw l F
    · have b : ¬ -weight l m = tw (-l) F := by intro b; linarith
      rw [if_pos a, if_neg b, add_zero]
    · have b : -weight l m = tw (-l) F := by omega
      rw [if_neg a, if_pos b, zero_add]
  · have hc : coeff m F = 0 := notMem_support_iff.mp hm
    simp [hc]

variable [DecidableEq σ]

def ew (k : σ) : σ → ℤ := Pi.single k 1

theorem weight_ew (k : σ) (m : σ →₀ ℕ) : weight (ew k) m = (m k : ℤ) := by
  unfold ew
  rw [weight_single_index, nsmul_eq_mul, mul_one]

theorem eq_monomial_of_support {F : MvPolynomial σ ℝ} {m0 : σ →₀ ℕ}
    (h : ∀ m ∈ F.support, m = m0) : F = monomial m0 (coeff m0 F) := by
  classical
  ext m
  rw [coeff_monomial]
  by_cases e : m0 = m
  · rw [if_pos e, e]
  · rw [if_neg e]
    by_contra hc
    exact e (h m (mem_support_iff.mpr hc)).symm

theorem isTerm_of_wid_zero {F : MvPolynomial σ ℝ} (hF : F ≠ 0) (h : ∀ k, wid (ew k) F = 0) :
    IsTerm F := by
  obtain ⟨m0, hm0⟩ := Finsupp.support_nonempty_iff.mpr hF
  have key : ∀ m ∈ F.support, m = m0 := by
    intro m hm
    ext k
    have a := weight_of_wid_zero (h k) hm
    have b := weight_of_wid_zero (h k) hm0
    rw [weight_ew] at a b
    exact_mod_cast a.trans b.symm
  exact ⟨m0, coeff m0 F, mem_support_iff.mp hm0, eq_monomial_of_support key⟩

theorem isTerm_of_mul_eq_term {A B : MvPolynomial σ ℝ} (h : IsTerm (A * B)) : IsTerm A := by
  have hAB := h.ne_zero
  have hA : A ≠ 0 := left_ne_zero_of_mul hAB
  have hB : B ≠ 0 := right_ne_zero_of_mul hAB
  apply isTerm_of_wid_zero hA
  intro k
  have e : wid (ew k) (A * B) = 0 := by
    obtain ⟨m, c, hc, hm⟩ := h
    rw [hm]
    unfold wid
    rw [tw_monomial _ _ hc, tw_monomial _ _ hc, weight_neg_w]
    ring
  rw [wid_mul _ hA hB] at e
  have h1 := wid_nonneg (ew k) hA
  have h2 := wid_nonneg (ew k) hB
  linarith

theorem facet_split {f : MvPolynomial σ ℝ} {l : σ → ℤ} (hf : f ≠ 0) (hw : wid l f = 2)
    (x : σ → ℝ)
    (hdisc : (eval x (f - topForm (-l) f - topForm l f)) ^ 2
      - 4 * eval x (topForm (-l) f) * eval x (topForm l f) < 0)
    (U V W : MvPolynomial σ ℝ) (p : σ →₀ ℕ) (c : ℝ) (hc : c ≠ 0)
    (hbez : U * topForm (-l) f + V * f + W * topForm l f = monomial p c) :
    ∀ A B, A * B = f → IsTerm A ∨ IsTerm B := by
  have content : ∀ A B : MvPolynomial σ ℝ, A ≠ 0 → B ≠ 0 → A * B = f → wid l A = 0 →
      IsTerm A := by
    intro A B hA hB hAB h0
    have t2 : topForm l f = A * topForm l B := by
      rw [← hAB, topForm_mul hA hB, topForm_of_wid_zero h0]
    have t0 : topForm (-l) f = A * topForm (-l) B := by
      rw [← hAB, topForm_mul hA hB, topForm_of_wid_zero (by rw [wid_neg]; exact h0)]
    apply isTerm_of_mul_eq_term (B := U * topForm (-l) B + V * B + W * topForm l B)
    refine ⟨p, c, hc, ?_⟩
    rw [← hbez, t2, t0, ← hAB]
    ring
  intro A B hAB
  have hA : A ≠ 0 := by rintro rfl; rw [zero_mul] at hAB; exact hf hAB.symm
  have hB : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact hf hAB.symm
  have hsum : wid l A + wid l B = 2 := by rw [← wid_mul l hA hB, hAB, hw]
  have hA0 := wid_nonneg l hA
  have hB0 := wid_nonneg l hB
  rcases (show wid l A = 0 ∨ wid l B = 0 ∨ (wid l A = 1 ∧ wid l B = 1) by omega) with
    h | h | ⟨h1, h2⟩
  · exact Or.inl (content A B hA hB hAB h)
  · exact Or.inr (content B A hB hA (by rw [mul_comm]; exact hAB) h)
  · exfalso
    have t2 : topForm l f = topForm l A * topForm l B := by rw [← hAB, topForm_mul hA hB]
    have t0 : topForm (-l) f = topForm (-l) A * topForm (-l) B := by
      rw [← hAB, topForm_mul hA hB]
    have eA := eq_add_of_wid_one h1
    have eB := eq_add_of_wid_one h2
    set A2 := topForm l A
    set A0 := topForm (-l) A
    set B2 := topForm l B
    set B0 := topForm (-l) B
    have hf' : f = (A2 + A0) * (B2 + B0) := by rw [← eA, ← eB, hAB]
    have key : (f - topForm (-l) f - topForm l f) ^ 2 - 4 * topForm (-l) f * topForm l f
        = (A2 * B0 - A0 * B2) ^ 2 := by
      rw [t2, t0, hf']
      ring
    have hev := congrArg (eval x) key
    simp only [map_sub, map_pow, map_mul, map_ofNat] at hev hdisc
    nlinarith [hev, sq_nonneg (eval x A2 * eval x B0 - eval x A0 * eval x B2)]

omit [DecidableEq σ] in

theorem not_mixed {P G H : MvPolynomial σ ℝ} (hGH : G * H = P) (hG : G ≠ 0) (hH : H ≠ 0)
    {ω₁ ω₂ : σ → ℤ} (hmeet : tw (ω₁ + ω₂) P = tw ω₁ P + tw ω₂ P)
    (hedge : ¬ IsTerm (topForm ω₂ (topForm ω₁ P))) :
    ¬ (IsTerm (topForm ω₁ H) ∧ IsTerm (topForm ω₂ G)) := by
  rintro ⟨h1, h2⟩
  apply hedge
  have mG := tw_add_of_mul hG hH (by rw [hGH]; exact hmeet)
  have hc := topForm_comm hG mG
  rw [← hGH, topForm_mul hG hH, topForm_mul (topForm_ne_zero hG) (topForm_ne_zero hH), hc,
    h2.topForm_eq ω₁, h1.topForm_eq ω₂]
  exact h2.mul h1

omit [DecidableEq σ] in

theorem same_type {P G H : MvPolynomial σ ℝ} (hGH : G * H = P) (hG : G ≠ 0) (hH : H ≠ 0)
    {ω₁ ω₂ : σ → ℤ}
    (hirr₁ : IsTerm (topForm ω₁ G) ∨ IsTerm (topForm ω₁ H))
    (hirr₂ : IsTerm (topForm ω₂ G) ∨ IsTerm (topForm ω₂ H))
    (hmeet : tw (ω₁ + ω₂) P = tw ω₁ P + tw ω₂ P)
    (hedge : ¬ IsTerm (topForm ω₂ (topForm ω₁ P))) :
    IsTerm (topForm ω₁ H) ↔ IsTerm (topForm ω₂ H) := by
  have n1 := not_mixed hGH hG hH hmeet hedge
  have n2 := not_mixed (by rw [mul_comm]; exact hGH) hH hG hmeet hedge
  constructor
  · intro h1
    rcases hirr₂ with h | h
    · exact absurd ⟨h1, h⟩ n1
    · exact h
  · intro h2
    rcases hirr₁ with h | h
    · exact absurd ⟨h, h2⟩ n2
    · exact h

theorem same_point {P G H : MvPolynomial σ ℝ} (hGH : G * H = P) (hG : G ≠ 0) (hH : H ≠ 0)
    {ω₁ ω₂ : σ → ℤ} (hmeet : tw (ω₁ + ω₂) P = tw ω₁ P + tw ω₂ P)
    {h₁ h₂ : σ →₀ ℕ} {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (e₁ : topForm ω₁ H = monomial h₁ c₁) (e₂ : topForm ω₂ H = monomial h₂ c₂) : h₁ = h₂ := by
  classical
  have mH := tw_add_of_mul hH hG (by rw [mul_comm, hGH]; exact hmeet)
  have hc := topForm_comm hH mH
  rw [e₁, e₂, topForm_monomial _ _ hc₁, topForm_monomial _ _ hc₂] at hc
  have h := congrArg (coeff h₁) hc
  rw [coeff_monomial, coeff_monomial, if_pos rfl] at h
  by_contra hne
  rw [if_neg (Ne.symm hne)] at h
  exact hc₁ h

theorem weight_eq_tw_of_topForm {ω : σ → ℤ} {H : MvPolynomial σ ℝ} {h : σ →₀ ℕ} {c : ℝ}
    (hc : c ≠ 0) (e : topForm ω H = monomial h c) : weight ω h = tw ω H := by
  classical
  have := congrArg (coeff h) e
  rw [coeff_topForm, coeff_monomial, if_pos rfl] at this
  by_contra hn
  rw [if_neg hn] at this
  exact hc this.symm

theorem isTerm_of_coordinate_faces {H : MvPolynomial σ ℝ} (hH : H ≠ 0) (h : σ →₀ ℕ)
    (hpos : ∀ k, ∃ c, c ≠ 0 ∧ topForm (ew k) H = monomial h c)
    (hneg : ∀ k, ∃ c, c ≠ 0 ∧ topForm (-ew k) H = monomial h c) : IsTerm H := by
  apply isTerm_of_wid_zero hH
  intro k
  obtain ⟨c, hc, e⟩ := hpos k
  obtain ⟨c', hc', e'⟩ := hneg k
  have a := weight_eq_tw_of_topForm hc e
  have b := weight_eq_tw_of_topForm hc' e'
  unfold wid
  rw [← a, ← b, weight_neg_w]
  ring

omit [DecidableEq σ] in

theorem exponent_zero_of_term_dvd {G H P : MvPolynomial σ ℝ} (hGH : G * H = P)
    {m : σ →₀ ℕ} {c : ℝ} (hG : G = monomial m c)
    (hP : ∀ k, ∃ p ∈ P.support, p k = 0) : m = 0 := by
  classical
  ext k
  obtain ⟨p, hp, hpk⟩ := hP k
  rw [← hGH, hG, mem_support_iff, coeff_monomial_mul'] at hp
  split_ifs at hp with hle
  · have := hle k
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  · exact absurd rfl hp

end

end CompactSourcePZero
end SevenGaps
end Gravity
end RecognitionPhysics
