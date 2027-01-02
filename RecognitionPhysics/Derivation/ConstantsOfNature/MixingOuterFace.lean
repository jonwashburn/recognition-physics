import RecognitionPhysics.Derivation.ConstantsOfNature.MixingPhaseRecovery

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

theorem on_outer_face {r : Reading} {m : Mixing} (h : Matches r m)
    (e : r.e3 = 1) : m 1 = π/2 := by
  have a := angleOf_inverse h.1.2.1
  rw [← (slots h).1,e] at a
  have b := angleOf_inverse (x := π/2) ⟨by positivity, le_rfl⟩
  rw [sin_pi_div_two, one_pow] at b
  exact a.symm.trans b

theorem outer_range {x z : ℝ} (hx : Angle x) (hz : Angle z) (t : ℝ) :
    center x (π/2) z + 2 * arm x (π/2) z * cos t ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · rw [← mu1_square]
    exact Complex.normSq_nonneg _
  · have h : 0 ≤ 2 * arm x (π/2) z := by
      rw [arm, sin_pi_div_two, mul_one]
      exact mul_nonneg (by norm_num) (mul_nonneg
        (mul_nonneg (sin_nonneg_angle hx) (cos_nonneg_angle hz))
        (mul_nonneg (cos_nonneg_angle hx) (sin_nonneg_angle hz)))
    calc
      _ ≤ center x (π/2) z + 2 * arm x (π/2) z * 1 :=
        add_le_add_right (mul_le_mul_of_nonneg_left (cos_le_one t) h) _
      _ = sin (x + z)^2 := by rw [center, arm, sin_pi_div_two, sin_add]; ring
      _ ≤ 1 := sin_sq_le_one _

theorem edge_of_match {r : Reading} {m : Mixing} (h : Matches r m)
    (e : r.e3 = 1) : Edge r := by
  obtain ⟨_,a,b,c,d⟩ := slots h
  have y := on_outer_face h e
  rw [y] at a b c d
  refine ⟨e,?_,?_,?_,?_⟩
  · simpa using a
  · simpa using b
  · simpa [strength] using d
  · rw [c]
    exact outer_range h.1.1 h.1.2.2.1 _

theorem edge_family {r : Reading} (e : Edge r) {t : ℝ} (ht : Phase t) :
    Matches r (pack (angleOf r.mu1) (π/2) 0 t) := by
  have p : 0 ≤ π/2 := by positivity
  refine ⟨⟨angleOf_angle _, ⟨p, le_rfl⟩, ⟨le_rfl, p⟩, ht⟩, ?_⟩
  rw [sample_pack]
  obtain ⟨a,b,c,d,h⟩ := e
  apply reading_eq <;> simp [a,b,c,d,center,strength,arm,angleOf_square h]

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
