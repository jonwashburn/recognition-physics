import Mathlib

namespace RecognitionPhysics.Derivation.Constants.IntegralUnitTests

noncomputable section

variable {I B : Type}

def SpanOn (s : Finset B) (D : I → B → ℤ) (x : I → ℝ) : Prop :=
  ∃ t : B → ℝ, ∀ i, x i = ∑ k ∈ s, (D i k : ℝ) * t k

def reduce (D : I → B → ℤ) (a : I) (k : B) (i : I) (j : B) : ℤ :=
  D a k * D i j - D i k * D a j

def project (D : I → B → ℤ) (a : I) (k : B) (x : I → ℝ) (i : I) : ℝ :=
  (D a k : ℝ) * x i - D i k * x a

theorem reduce_sum (D : I → B → ℤ) (a i : I) (k : B) (s : Finset B) (t : B → ℝ) :
    ∑ j ∈ s, (reduce D a k i j : ℝ) * t j =
      D a k * (∑ j ∈ s, D i j * t j) - D i k * (∑ j ∈ s, D a j * t j) := by
  simp only [reduce, Int.cast_sub, Int.cast_mul, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

theorem pivot [DecidableEq B] (D : I → B → ℤ) (s : Finset B) {k : B}
    (hk : k ∉ s) {a : I} (hp : D a k ≠ 0) (x : I → ℝ) :
    SpanOn (insert k s) D x ↔ SpanOn s (reduce D a k) (project D a k x) := by
  have hn : (D a k : ℝ) ≠ 0 := by exact_mod_cast hp
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun i => ?_⟩
    rw [reduce_sum, project, ht i, ht a, Finset.sum_insert hk, Finset.sum_insert hk]
    ring
  · rintro ⟨t, ht⟩
    let c := (x a - ∑ j ∈ s, (D a j : ℝ) * t j) / D a k
    let u := Function.update t k c
    have he (i : I) : ∑ j ∈ s, (D i j : ℝ) * u j = ∑ j ∈ s, (D i j : ℝ) * t j := by
      apply Finset.sum_congr rfl
      intro j hj
      have h : j ≠ k := fun e => hk (e ▸ hj)
      simp [u, h]
    refine ⟨u, fun i => ?_⟩
    have h := ht i
    rw [project, reduce_sum] at h
    rw [Finset.sum_insert hk, he, show u k = c from Function.update_self ..]
    dsimp only [c]
    field_simp
    linarith

variable [Fintype I]

def test (z : I → ℤ) (x : I → ℝ) : ℝ := ∑ i, (z i : ℝ) * x i

def back [DecidableEq I] (D : I → B → ℤ) (a : I) (k : B) (z : I → ℤ) (i : I) : ℤ :=
  D a k * z i - if a = i then ∑ j, z j * D j k else 0

theorem back_test [DecidableEq I] (D : I → B → ℤ) (a : I) (k : B) (z : I → ℤ)
    (x : I → ℝ) : test (back D a k z) x = test z (project D a k x) := by
  simp only [test, back, project, Int.cast_sub, Int.cast_mul, Int.cast_ite, Int.cast_sum,
    Int.cast_zero, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]
  congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

/-- Eliminate one base column at a time. Zero columns require no pivot.
    The tests are indexed by the original rows and may include zero tests. -/
theorem elimination (s : Finset B) (D : I → B → ℤ) :
    ∃ Z : I → I → ℤ, ∀ x, SpanOn s D x ↔ ∀ i, test (Z i) x = 0 := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty =>
    refine ⟨fun i j => if i = j then 1 else 0, fun x => ?_⟩
    simp [SpanOn, test, ite_mul]
  | @insert k s hk ih =>
    by_cases hp : ∃ a, D a k ≠ 0
    · obtain ⟨a, ha⟩ := hp
      obtain ⟨Z, h⟩ := ih (reduce D a k)
      refine ⟨fun i => back D a k (Z i), fun x => ?_⟩
      simp only [pivot D s hk ha, h, back_test]
    · push_neg at hp
      obtain ⟨Z, h⟩ := ih D
      refine ⟨Z, fun x => ?_⟩
      rw [← h]
      simp [SpanOn, Finset.sum_insert hk, hp]

end

end RecognitionPhysics.Derivation.Constants.IntegralUnitTests
