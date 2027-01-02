import RecognitionPhysics.Derivation.Constants.UnitTable

namespace RecognitionPhysics.Derivation.Constants.UnitEquivalence

noncomputable section

open IntegralUnitTests UnitTable

abbrev Positive (I : Type) := I → {r : ℝ // 0 < r}

variable {I B : Type}

def logs (x : Positive I) (i : I) := Real.log (x i).val

def positiveExp (t : I → ℝ) : Positive I := fun i => ⟨Real.exp (t i), Real.exp_pos _⟩

theorem logs_exp (t : I → ℝ) : logs (positiveExp t) = t := by
  funext i
  simp [logs, positiveExp]

theorem log_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x = Real.log y ↔ x = y := by
  exact ⟨fun h => by simpa [Real.exp_log hx, Real.exp_log hy] using congrArg Real.exp h,
    congrArg Real.log⟩

def monomial [Fintype I] (z : I → ℤ) (x : Positive I) : ℝ := ∏ i, (x i).val ^ z i

theorem monomial_pos [Fintype I] (z : I → ℤ) (x : Positive I) : 0 < monomial z x :=
  Finset.prod_pos fun i _ => zpow_pos (x i).property _

theorem log_monomial [Fintype I] (z : I → ℤ) (x : Positive I) :
    Real.log (monomial z x) = test z (logs x) := by
  unfold monomial test logs
  rw [Real.log_prod (fun i _ => (zpow_pos (x i).property (z i)).ne.symm)]
  simp only [Real.log_zpow]

variable [Fintype B]

/-- One positive base change must account for every entry. -/
def Equivalent (D : I → B → ℤ) (x y : Positive I) : Prop :=
  ∃ u : Positive B, ∀ i, (y i).val = (x i).val * monomial (D i) u

theorem equivalent_iff_linear (D : I → B → ℤ) (x y : Positive I) :
    Equivalent D x y ↔ ∃ t, (fun i => logs y i - logs x i) = linear D t := by
  have e (u : Positive B) (i : I) :
      (y i).val = (x i).val * monomial (D i) u ↔
      logs y i - logs x i = linear D (logs u) i := by
    rw [← log_eq (y i).property (mul_pos (x i).property (monomial_pos _ _)),
      Real.log_mul (x i).property.ne.symm (monomial_pos _ _).ne.symm, log_monomial]
    rw [sub_eq_iff_eq_add, add_comm]
    rfl
  constructor
  · rintro ⟨u, h⟩
    exact ⟨logs u, funext fun i => (e u i).1 (h i)⟩
  · rintro ⟨t, h⟩
    refine ⟨positiveExp t, fun i => (e _ i).2 ?_⟩
    rw [logs_exp]
    exact congrFun h i

variable [Fintype I]

theorem test_diff (z : I → ℤ) (x y : Positive I) :
    test z (fun i => logs y i - logs x i) = 0 ↔ monomial z x = monomial z y := by
  rw [← log_eq (monomial_pos _ _) (monomial_pos _ _), log_monomial, log_monomial]
  simp only [test, mul_sub, Finset.sum_sub_distrib, sub_eq_zero]
  exact eq_comm

/-- Every failed joint rescaling has a dimensionless integer product as a witness. -/
theorem equivalent_iff_all (D : I → B → ℤ) (x y : Positive I) :
    Equivalent D x y ↔ ∀ z, Balanced D z → monomial z x = monomial z y := by
  simp only [equivalent_iff_linear, image_iff, test_diff]

/-- One family suffices for every pair of positive tables with these dimensions. -/
theorem finite_classification (D : I → B → ℤ) :
    ∃ Z : I → I → ℤ, (∀ i, Balanced D (Z i)) ∧
      ∀ x y, Equivalent D x y ↔ ∀ i, monomial (Z i) x = monomial (Z i) y := by
  obtain ⟨Z, hb, he⟩ := finite_tests D
  exact ⟨Z, hb, fun x y => by simp only [equivalent_iff_linear, he, test_diff]⟩

theorem monomial_invariant_iff (D : I → B → ℤ) (z : I → ℤ) :
    (∀ x y, Equivalent D x y → monomial z x = monomial z y) ↔ Balanced D z := by
  constructor
  · intro h
    apply (balanced_iff D z).2
    intro t
    have he : Equivalent D (positiveExp (fun _ => 0)) (positiveExp (linear D t)) := by
      rw [equivalent_iff_linear]
      exact ⟨t, by simp [logs_exp]⟩
    have ht := (test_diff z _ _).2 (h _ _ he)
    simpa [logs_exp] using ht
  · exact fun hz x y h => (equivalent_iff_all D x y).1 h z hz

/-- Even a discontinuous observable factors through the same finite list of readings. -/
theorem finite_factorization (D : I → B → ℤ) :
    ∃ Z : I → I → ℤ, (∀ i, Balanced D (Z i)) ∧
      ∀ {α : Type} (F : Positive I → α),
        (∀ x y, Equivalent D x y → F x = F y) ↔
          ∃ g : (I → ℝ) → α, ∀ x, F x = g (fun i => monomial (Z i) x) := by
  classical
  obtain ⟨Z, hb, he⟩ := finite_classification D
  refine ⟨Z, hb, fun {α} F => ?_⟩
  let f (x : Positive I) (i : I) := monomial (Z i) x
  constructor
  · intro h
    let g (v : I → ℝ) := if e : ∃ x, f x = v then F e.choose else F (positiveExp fun _ => 0)
    refine ⟨g, fun x => ?_⟩
    have ex : ∃ y, f y = f x := ⟨x, rfl⟩
    change F x = g (f x)
    dsimp only [g]
    rw [dif_pos ex]
    exact h _ _ ((he _ _).2 (fun i => congrFun ex.choose_spec.symm i))
  · rintro ⟨g, hg⟩ x y h
    rw [hg x, hg y]
    exact congrArg g (funext ((he x y).1 h))

end

end RecognitionPhysics.Derivation.Constants.UnitEquivalence
