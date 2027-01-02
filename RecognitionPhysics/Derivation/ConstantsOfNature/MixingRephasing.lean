import RecognitionPhysics.Derivation.ConstantsOfNature.MixingSignAmbiguity

/-! # Complete invariants of the five displayed mixing entries

Rows and columns can be multiplied independently by arbitrary complex
numbers of squared norm one. The four measured squares and the signed
quartet separate the resulting classes for the supplied entry formulas.
-/

namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

def Related (u v : Entries) : Prop :=
  ∃ a b p q r : ℂ, Complex.normSq a = 1 ∧ Complex.normSq b = 1 ∧
    Complex.normSq p = 1 ∧ Complex.normSq q = 1 ∧ Complex.normSq r = 1 ∧
    rephase u a b p q r = v

def displayed (m : Mixing) : Entries := entries (m 0) (m 1) (m 2) (m 3)

/-- A zero entry permits every unit phase. -/
theorem phase_factor {x y : ℂ} (h : Complex.normSq x = Complex.normSq y) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧ x * u = y := by
  by_cases hx : x = 0
  · subst x
    have hy := Complex.normSq_eq_zero.mp (h.symm.trans (map_zero _))
    exact ⟨1,map_one _,by simp [hy]⟩
  have e : x * (y / x) = y := mul_div_cancel₀ y hx
  refine ⟨y/x,?_,e⟩
  apply mul_left_cancel₀ (show Complex.normSq x ≠ 0 from mt Complex.normSq_eq_zero.mp hx)
  rw [← Complex.normSq_mul, e, mul_one, h]

/-- A common phase is determined by a nonzero component. This existence
statement also covers pairs where either or both components vanish. -/
theorem joint_phase {x y z w : ℂ} (h : Complex.normSq x = Complex.normSq z)
    (k : Complex.normSq y = Complex.normSq w) (q : x * conj y = z * conj w) :
    ∃ u : ℂ, Complex.normSq u = 1 ∧ x * u = z ∧ y * u = w := by
  by_cases hx : x = 0
  · subst x
    obtain ⟨u,hu,e⟩ := phase_factor k
    have hz := Complex.normSq_eq_zero.mp (h.symm.trans (map_zero _))
    exact ⟨u,hu,by simp [hz],e⟩
  obtain ⟨u,hu,e⟩ := phase_factor h
  have hn : u ≠ 0 := by intro he; simp [he] at hu
  refine ⟨u,hu,e,?_⟩
  have t : x*u * conj (y*u) = x*u * conj w := by
    calc
      _ = (x * conj y) * (u * conj u) := by rw [map_mul]; ring
      _ = _ := by rw [Complex.mul_conj, hu, Complex.ofReal_one, mul_one, q, e]
  exact (starRingEnd ℂ).injective (mul_left_cancel₀ (mul_ne_zero hx hn) t)

/-- For unrestricted five-entry arrays the missing squared norm and
the real part of the quartet must also be supplied. -/
theorem related_iff (u v : Entries) :
    Related u v ↔ Complex.normSq u.e1 = Complex.normSq v.e1 ∧
      Complex.normSq u.e2 = Complex.normSq v.e2 ∧ Complex.normSq u.e3 = Complex.normSq v.e3 ∧
      Complex.normSq u.mu1 = Complex.normSq v.mu1 ∧ Complex.normSq u.mu3 = Complex.normSq v.mu3 ∧
      quartet u = quartet v := by
  constructor
  · rintro ⟨a,b,p,q,r,ha,hb,hp,hq,hr,rfl⟩
    rw [quartet_rephase u ha hb hp hr]
    simp [rephase,Complex.normSq_mul,ha,hb,hp,hq,hr]
  rintro ⟨h1,h2,h3,k1,k3,hq⟩
  have e (w : Entries) : (w.mu1 * conj w.e1) * conj (w.mu3 * conj w.e3) = quartet w := by
    simp [quartet]
    ring
  have he := (e u).trans (hq.trans (e v).symm)
  obtain ⟨b,hb,b1,b3⟩ := joint_phase (by simp [Complex.normSq_mul,h1,k1] :
      Complex.normSq (u.mu1 * conj u.e1) = Complex.normSq (v.mu1 * conj v.e1))
    (by simp [Complex.normSq_mul,h3,k3]) he
  obtain ⟨p,hp,mp,ep⟩ := joint_phase
    (show Complex.normSq (b * u.mu1) = Complex.normSq v.mu1 by simp [hb,k1]) h1
    (by rw [mul_assoc,mul_comm b,b1])
  obtain ⟨r,hr,mr,er⟩ := joint_phase
    (show Complex.normSq (b * u.mu3) = Complex.normSq v.mu3 by simp [hb,k3]) h3
    (by rw [mul_assoc,mul_comm b,b3])
  obtain ⟨q,hq2,eq⟩ := phase_factor h2
  refine ⟨1,b,p,q,r,map_one _,hb,hp,hq2,hr,?_⟩
  simp only [rephase, one_mul, ep, eq, er, mp, mr]

theorem first_square (m : Mixing) :
    Complex.normSq (displayed m).e1 = 1 - (sample m).e3 - (sample m).e2 := by
  have s := sample_pack (m 0) (m 1) (m 2) (m 3)
  rw [pack_slots] at s
  rw [s]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin, displayed, entries, Complex.normSq_apply,
    cos_square]
  linear_combination cos (m 1)^2 * sin_sq_add_cos_sq (m 0) +
    (1 - sin (m 0)^2) * sin_sq_add_cos_sq (m 1)

theorem real_quartet (m : Mixing) :
    2 * (quartet (displayed m)).re = (sample m).e2 - (sample m).mu3 +
      (1 - (sample m).e3 - (sample m).e2) * (sample m).mu3 -
      (1 - (sample m).e3) * (sample m).mu1 := by
  have s := sample_pack (m 0) (m 1) (m 2) (m 3)
  rw [pack_slots] at s
  have e (x y z t : ℝ) : (quartet (entries x y z t)).re =
      -(cos y ^ 2) * (arm x y z * cos t + (cos x * sin z * sin y)^2) := by
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin, entries, quartet, arm, Complex.mul_re, Complex.mul_im]
    linear_combination -(cos y ^ 2 * (cos x * sin z * sin y)^2) * sin_sq_add_cos_sq t
  rw [s, displayed, e]
  simp only [center,mul_pow,cos_square]
  ring

/-- No angle ranges or nonvanishing conditions are needed for this equivalence. -/
theorem sample_iff_related (m n : Mixing) :
    sample m = sample n ↔ Related (displayed m) (displayed n) := by
  constructor
  · intro e
    apply (related_iff _ _).mpr
    refine ⟨by rw [first_square,first_square,e],congrArg Reading.e2 e,congrArg Reading.e3 e,
      congrArg Reading.mu1 e,congrArg Reading.mu3 e,?_⟩
    apply Complex.ext
    · apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
      rw [real_quartet,real_quartet,e]
    exact congrArg Reading.j e
  rintro ⟨a,b,p,q,r,ha,hb,hp,hq,hr,h⟩
  change observe (displayed m) = observe (displayed n)
  rw [← h, observe_rephase _ ha hb hp hq hr]

end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
