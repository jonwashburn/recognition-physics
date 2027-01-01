import RecognitionPhysics.Derivation.Foundation.HylleraasLogConstants

namespace RecognitionPhysics.Derivation.Foundation.HeliumCertTools

open HylleraasPolyList HPoly HylleraasLogConstants

def expEq (m n : Mono) : Bool := m.A == n.A && m.B == n.B && m.C == n.C

def coeffAt (p : HPoly) (k : Mono) : ℚ := ((p.filter (expEq k)).map Mono.q).sum

def zeroCheck (K p : HPoly) : Bool :=
  p.all (fun m => K.any (expEq m)) && K.all (fun k => coeffAt p k == 0)

theorem expEq_iff (m n : Mono) : expEq m n = true ↔ m.A = n.A ∧ m.B = n.B ∧ m.C = n.C := by
  simp [expEq, Bool.and_eq_true, beq_iff_eq, and_assoc]

variable {s t u : ℝ}

theorem eval_filter_add (p : HPoly) (f : Mono → Bool) :
    eval (p.filter f) s t u + eval (p.filter fun m => !f m) s t u = eval p s t u := by
  induction p with
  | nil => simp
  | cons m p ih =>
    by_cases h : f m = true
    · simp only [List.filter_cons, h, Bool.not_true, if_true, eval_cons]
      simp only [Bool.false_eq_true, if_false]
      linarith
    · have h' : f m = false := by simpa using h
      simp only [List.filter_cons, h', Bool.not_false, if_true, eval_cons]
      simp only [Bool.false_eq_true, if_false]
      linarith

theorem eval_filter_expEq (p : HPoly) (k : Mono) :
    eval (p.filter (expEq k)) s t u = (coeffAt p k : ℝ) * (s ^ k.A * t ^ k.B * u ^ k.C) := by
  induction p with
  | nil => simp [coeffAt]
  | cons m p ih =>
    by_cases h : expEq k m = true
    · obtain ⟨hA, hB, hC⟩ := (expEq_iff k m).1 h
      simp only [List.filter_cons, h, if_true, eval_cons, coeffAt, List.map_cons,
        List.sum_cons, Rat.cast_add] at ih ⊢
      rw [ih]; simp only [evalM, hA, hB, hC]; ring
    · have h' : expEq k m = false := by simpa using h
      simp only [List.filter_cons, h', Bool.false_eq_true, if_false, coeffAt] at ih ⊢
      exact ih

theorem coeffAt_filter_not (p : HPoly) (k k' : Mono) :
    coeffAt (p.filter fun m => !expEq k m) k' = coeffAt p k' ∨
      coeffAt (p.filter fun m => !expEq k m) k' = 0 := by
  by_cases hk : k'.A = k.A ∧ k'.B = k.B ∧ k'.C = k.C
  · right
    unfold coeffAt
    rw [List.filter_filter]
    have : ∀ m ∈ p, (expEq k' m && !expEq k m) = false := by
      intro m _
      cases h1 : expEq k' m
      · rfl
      · obtain ⟨a1, b1, c1⟩ := (expEq_iff k' m).1 h1
        have : expEq k m = true := (expEq_iff k m).2 ⟨hk.1 ▸ a1, hk.2.1 ▸ b1, hk.2.2 ▸ c1⟩
        simp [this]
    rw [List.filter_eq_nil_iff.2 (fun m hm => by simp [this m hm])]
    rfl
  · left
    unfold coeffAt
    rw [List.filter_filter]
    congr 2
    refine List.filter_congr fun m _ => ?_
    cases h1 : expEq k' m
    · rfl
    · obtain ⟨a1, b1, c1⟩ := (expEq_iff k' m).1 h1
      have : expEq k m = false := by
        cases h2 : expEq k m
        · rfl
        · obtain ⟨a2, b2, c2⟩ := (expEq_iff k m).1 h2
          exact absurd ⟨a1.trans a2.symm, b1.trans b2.symm, c1.trans c2.symm⟩ hk
      simp [this]

theorem eval_eq_zero_of_keys (K : HPoly) :
    ∀ p : HPoly, (∀ m ∈ p, ∃ k ∈ K, expEq m k = true) → (∀ k ∈ K, coeffAt p k = 0) →
      ∀ s t u : ℝ, eval p s t u = 0 := by
  induction K with
  | nil =>
    intro p hcov _ s t u
    cases p with
    | nil => simp
    | cons m p => obtain ⟨k, hk, _⟩ := hcov m (by simp); simp at hk
  | cons k K ih =>
    intro p hcov hzero s t u
    rw [← eval_filter_add p (expEq k), eval_filter_expEq, hzero k (by simp)]
    simp only [Rat.cast_zero, zero_mul, zero_add]
    refine ih _ ?_ ?_ s t u
    · intro m hm
      rw [List.mem_filter] at hm
      obtain ⟨k', hk', hmk'⟩ := hcov m hm.1
      rcases List.mem_cons.1 hk' with rfl | hk'
      · exfalso
        obtain ⟨a, b, c⟩ := (expEq_iff m k').1 hmk'
        have : expEq k' m = true := (expEq_iff k' m).2 ⟨a.symm, b.symm, c.symm⟩
        simp [this] at hm
      · exact ⟨k', hk', hmk'⟩
    · intro k' hk'
      rcases coeffAt_filter_not p k k' with h | h
      · rw [h]; exact hzero k' (List.mem_cons_of_mem k hk')
      · exact h

theorem eval_eq_zero_of_zeroCheck (K p : HPoly) (h : zeroCheck K p = true) (s t u : ℝ) :
    eval p s t u = 0 := by
  simp only [zeroCheck, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq] at h
  exact eval_eq_zero_of_keys K p (fun m hm => h.1 m hm) (fun k hk => h.2 k hk) s t u

theorem eval_eq_of_zeroCheck (K p q : HPoly) (h : zeroCheck K (q ++ smul (-1) p) = true)
    (s t u : ℝ) : eval q s t u = eval p s t u := by
  have := eval_eq_zero_of_zeroCheck K _ h s t u
  rw [eval_append, eval_smul] at this
  push_cast at this
  linarith

def triSr (κ : ℚ) (X Y : HPoly) : ℚ :=
  (X.map fun x => (Y.map fun y => x.q * y.q * (momS1 (x.A + y.A) (x.B + y.B) (x.C + y.C) κ).1).sum).sum

def triSl (κ : ℚ) (X Y : HPoly) : ℚ :=
  (X.map fun x => (Y.map fun y => x.q * y.q * (momS1 (x.A + y.A) (x.B + y.B) (x.C + y.C) κ).2.1).sum).sum

def triSp (κ : ℚ) (X Y : HPoly) : ℚ :=
  (X.map fun x => (Y.map fun y => x.q * y.q * (momS1 (x.A + y.A) (x.B + y.B) (x.C + y.C) κ).2.2).sum).sum

theorem momSr_mul (κ : ℚ) (X Y : HPoly) : momSr κ (mul X Y) = triSr κ X Y := by
  induction X with
  | nil => simp [mul, momSr, triSr]
  | cons x X ih =>
    simp only [mul, momSr, List.map_append, List.sum_append, triSr, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]; congr 1
    simp only [mulM, List.map_map]; rfl

theorem momSl_mul (κ : ℚ) (X Y : HPoly) : momSl κ (mul X Y) = triSl κ X Y := by
  induction X with
  | nil => simp [mul, momSl, triSl]
  | cons x X ih =>
    simp only [mul, momSl, List.map_append, List.sum_append, triSl, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]; congr 1
    simp only [mulM, List.map_map]; rfl

theorem momSp_mul (κ : ℚ) (X Y : HPoly) : momSp κ (mul X Y) = triSp κ X Y := by
  induction X with
  | nil => simp [mul, momSp, triSp]
  | cons x X ih =>
    simp only [mul, momSp, List.map_append, List.sum_append, triSp, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih]; congr 1
    simp only [mulM, List.map_map]; rfl

theorem triSr_append (κ : ℚ) (X₁ X₂ Y : HPoly) :
    triSr κ (X₁ ++ X₂) Y = triSr κ X₁ Y + triSr κ X₂ Y := by
  simp [triSr, List.map_append, List.sum_append]

theorem triSl_append (κ : ℚ) (X₁ X₂ Y : HPoly) :
    triSl κ (X₁ ++ X₂) Y = triSl κ X₁ Y + triSl κ X₂ Y := by
  simp [triSl, List.map_append, List.sum_append]

theorem triSp_append (κ : ℚ) (X₁ X₂ Y : HPoly) :
    triSp κ (X₁ ++ X₂) Y = triSp κ X₁ Y + triSp κ X₂ Y := by
  simp [triSp, List.map_append, List.sum_append]

theorem tri_append (κ : ℚ) (X₁ X₂ Y W : HPoly) :
    tri κ (X₁ ++ X₂) Y W = tri κ X₁ Y W + tri κ X₂ Y W := by
  simp [tri, List.map_append, List.sum_append]

theorem zeroCheck_planted :
    zeroCheck [⟨1, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨1, 1, 0, 0⟩]
      ([⟨1, 0, 0, 0⟩, ⟨-1, 2, 0, 0⟩] ++
        smul (-1) (mul [⟨1, 0, 0, 0⟩, ⟨1, 1, 0, 0⟩] [⟨1, 0, 0, 0⟩, ⟨-1, 1, 0, 0⟩])) = true := by
  decide +kernel

theorem zeroCheck_reject :
    zeroCheck [⟨1, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩, ⟨1, 1, 0, 0⟩]
      ([⟨1, 0, 0, 0⟩, ⟨1, 2, 0, 0⟩] ++
        smul (-1) (mul [⟨1, 0, 0, 0⟩, ⟨1, 1, 0, 0⟩] [⟨1, 0, 0, 0⟩, ⟨-1, 1, 0, 0⟩])) = false := by
  decide +kernel

theorem zeroCheck_reject_keys :
    zeroCheck [⟨1, 0, 0, 0⟩] ([⟨1, 0, 0, 0⟩, ⟨-1, 0, 0, 0⟩, ⟨1, 1, 0, 0⟩]) = false := by
  decide +kernel

end RecognitionPhysics.Derivation.Foundation.HeliumCertTools
