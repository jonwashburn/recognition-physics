import RecognitionPhysics.Derivation.Constants.UnitEquivalence

namespace RecognitionPhysics.Derivation.Constants.UnitSign

noncomputable section

open UnitTable UnitEquivalence

variable {I B : Type} [Fintype B]

def SignedEquivalent (D : I → B → ℤ) (x y : I → ℝ) : Prop :=
  ∃ u : Positive B, ∀ i, y i = x i * monomial (D i) u

def SameSigns (x y : I → ℝ) : Prop :=
  ∀ i, (x i = 0 ∧ y i = 0) ∨ 0 < y i / x i

abbrev Support (x : I → ℝ) := {i // x i ≠ 0}

def restricted (D : I → B → ℤ) (x : I → ℝ) (i : Support x) := D i.val

def ratios (x y : I → ℝ) (i : Support x) : {r : ℝ // 0 < r} :=
  if h : 0 < y i / x i then ⟨y i / x i, h⟩ else ⟨1, one_pos⟩

theorem ratio_value {x y : I → ℝ} (h : SameSigns x y) (i : Support x) :
    (ratios x y i).val = y i / x i := by
  have hp := (h i).resolve_left (fun e => i.property e.1)
  simp [ratios, hp]

def ones (S : Type) : Positive S := fun _ => ⟨1, one_pos⟩

/-- Zero entries cannot be divided out. They also impose no scale equation. -/
theorem signed_iff (D : I → B → ℤ) (x y : I → ℝ) :
    SignedEquivalent D x y ↔ SameSigns x y ∧
      Equivalent (restricted D x) (ones _) (ratios x y) := by
  constructor
  · rintro ⟨u, h⟩
    have ratio (i : I) (hi : x i ≠ 0) : y i / x i = monomial (D i) u := by
      rw [div_eq_iff hi, h i, mul_comm]
    have hs : SameSigns x y := by
      intro i
      by_cases hi : x i = 0
      · exact Or.inl ⟨hi, by simp [h i, hi]⟩
      · exact Or.inr (by rw [ratio i hi]; exact monomial_pos _ _)
    refine ⟨hs, u, fun i => ?_⟩
    rw [ratio_value hs, ratio i i.property]
    simp [ones, restricted]
  · rintro ⟨hs, u, h⟩
    refine ⟨u, fun i => ?_⟩
    by_cases hi : x i = 0
    · have hy := hs i
      simp [hi] at hy
      simp [hi, hy]
    · have e := h ⟨i, hi⟩
      rw [ratio_value hs] at e
      change y i / x i = 1 * monomial (D i) u at e
      rw [one_mul, div_eq_iff hi, mul_comm] at e
      exact e

theorem signed_finite [Fintype I] (D : I → B → ℤ) (x : I → ℝ) :
    ∃ Z : Support x → Support x → ℤ, (∀ i, Balanced (restricted D x) (Z i)) ∧
      ∀ y, SignedEquivalent D x y ↔ SameSigns x y ∧
        ∀ i, monomial (Z i) (ratios x y) = 1 := by
  obtain ⟨Z, hb, he⟩ := finite_classification (restricted D x)
  refine ⟨Z, hb, fun y => ?_⟩
  rw [signed_iff, he]
  simp only [monomial, ones, one_zpow, Finset.prod_const_one, eq_comm]

theorem signed_on_positive (D : I → B → ℤ) (x y : Positive I) :
    SignedEquivalent D (fun i => (x i).val) (fun i => (y i).val) ↔ Equivalent D x y := by
  rfl

theorem all_zero (D : I → B → ℤ) (y : I → ℝ) :
    SignedEquivalent D (fun _ => 0) y ↔ ∀ i, y i = 0 := by
  constructor
  · rintro ⟨u, hu⟩ i
    simpa using hu i
  · exact fun h => ⟨ones B, fun i => by simp [h i]⟩

theorem zero_dimensions (x y : I → ℝ) :
    SignedEquivalent (fun (_ : I) (_ : B) => 0) x y ↔ x = y := by
  constructor
  · rintro ⟨u, hu⟩
    exact funext (fun i => by simpa [monomial] using (hu i).symm)
  · rintro rfl
    exact ⟨ones B, fun i => by simp [monomial]⟩

end

end RecognitionPhysics.Derivation.Constants.UnitSign
