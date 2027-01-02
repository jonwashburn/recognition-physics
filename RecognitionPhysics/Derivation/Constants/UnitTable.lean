import RecognitionPhysics.Derivation.Constants.IntegralUnitTests

namespace RecognitionPhysics.Derivation.Constants.UnitTable

noncomputable section

open IntegralUnitTests

variable {I B : Type}

def linear [Fintype B] (D : I → B → ℤ) (t : B → ℝ) (i : I) : ℝ :=
  ∑ k, (D i k : ℝ) * t k

variable [Fintype I]

def charge (D : I → B → ℤ) (z : I → ℤ) (k : B) : ℤ := ∑ i, z i * D i k

def Balanced (D : I → B → ℤ) (z : I → ℤ) : Prop := ∀ k, charge D z k = 0

variable [Fintype B]

theorem test_linear (D : I → B → ℤ) (z : I → ℤ) (t : B → ℝ) :
    test z (linear D t) = ∑ k, (charge D z k : ℝ) * t k := by
  simp only [test, linear, charge, Int.cast_sum, Int.cast_mul,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem balanced_iff (D : I → B → ℤ) (z : I → ℤ) :
    Balanced D z ↔ ∀ t, test z (linear D t) = 0 := by
  classical
  constructor
  · intro h t
    simp [test_linear, show ∀ k, charge D z k = 0 from h]
  · intro h k
    have e := h (fun j => if k = j then 1 else 0)
    simpa [test_linear, mul_ite] using e

/-- Integer tests cut out the full real image. No column rank condition is needed. -/
theorem finite_tests (D : I → B → ℤ) :
    ∃ Z : I → I → ℤ, (∀ i, Balanced D (Z i)) ∧
      ∀ x, (∃ t, x = linear D t) ↔ ∀ i, test (Z i) x = 0 := by
  obtain ⟨Z, hZ⟩ := elimination Finset.univ D
  refine ⟨Z, fun i => (balanced_iff D (Z i)).2 (fun t => ?_), fun x => ?_⟩
  · exact (hZ (linear D t)).1 ⟨t, fun _ => rfl⟩ i
  · rw [← hZ]
    simp only [SpanOn, linear, funext_iff]

theorem image_iff (D : I → B → ℤ) (x : I → ℝ) :
    (∃ t, x = linear D t) ↔ ∀ z, Balanced D z → test z x = 0 := by
  constructor
  · rintro ⟨t, rfl⟩ z hz
    exact (balanced_iff D z).1 hz t
  · intro h
    obtain ⟨Z, hZ, he⟩ := finite_tests D
    exact (he x).2 (fun i => h _ (hZ i))

theorem obstruction_iff (D : I → B → ℤ) (x : I → ℝ) :
    (¬ ∃ t, x = linear D t) ↔ ∃ z, Balanced D z ∧ test z x ≠ 0 := by
  rw [image_iff]
  push_neg
  rfl

end

end RecognitionPhysics.Derivation.Constants.UnitTable
