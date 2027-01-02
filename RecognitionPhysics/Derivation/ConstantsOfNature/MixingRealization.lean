import RecognitionPhysics.Derivation.ConstantsOfNature.MixingCompletion

/-! # Realizing the public signed mixing data

The three angular rotations give a witness for every displayed list.
They also give representatives of every row and column rephasing class
of complex three by three matrices with orthonormal rows.
-/


namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

open scoped Matrix

theorem ortho_mul {U V : Full} (h : OrthoRows U) (g : OrthoRows V) : OrthoRows (U * V) := by
  have test (W : Full) : OrthoRows W ↔ W * Wᴴ = 1 := by
    constructor
    · intro r
      ext i j
      simpa [Matrix.mul_apply,Matrix.one_apply] using r i j
    intro r i j
    simpa [Matrix.mul_apply,Matrix.one_apply] using congrArg (fun T : Full => T i j) r
  rw [test,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc V,
    (test V).mp g,one_mul,(test U).mp h]

def turn12 (c : ℝ) (b : ℂ) : Full := !![↑c,b,0; -conj b,↑c,0; 0,0,1]

def turn13 (c : ℝ) (b : ℂ) : Full := !![↑c,0,b; 0,1,0; -conj b,0,↑c]

def turn23 (c : ℝ) (b : ℂ) : Full := !![1,0,0; 0,↑c,b; 0,-conj b,↑c]

theorem turns {c : ℝ} {b : ℂ} (h : c^2 + Complex.normSq b = 1) :
    OrthoRows (turn12 c b) ∧ OrthoRows (turn13 c b) ∧ OrthoRows (turn23 c b) := by
  have d : (c : ℂ) * c + b * conj b = 1 := by
    rw [Complex.mul_conj,← Complex.ofReal_mul,← Complex.ofReal_add,← sq,h,Complex.ofReal_one]
  refine ⟨?_,?_,?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [turn12,turn13,turn23,Fin.sum_univ_succ] <;> first | ring1 | linear_combination d

def realizing (x y z t : ℝ) : Full :=
  turn23 (cos z) (sin z) *
    (turn13 (cos y) (↑(sin y) * (↑(cos t) - ↑(sin t) * Complex.I)) *
    turn12 (cos x) (sin x))

theorem realizing_ortho (x y z t : ℝ) : OrthoRows (realizing x y z t) := by
  have d (a : ℝ) : cos a ^ 2 + Complex.normSq (sin a) = 1 := by
    simp [-Complex.ofReal_sin,Complex.normSq_apply,← sq,cos_sq_add_sin_sq]
  have e : Complex.normSq (↑(cos t) - ↑(sin t) * Complex.I) = 1 := by
    simp [-Complex.ofReal_cos,-Complex.ofReal_sin,Complex.normSq_apply,← sq,cos_sq_add_sin_sq]
  have r : cos y ^ 2 + Complex.normSq (↑(sin y) * (↑(cos t) - ↑(sin t) * Complex.I)) = 1 := by
    rw [Complex.normSq_mul,e,mul_one,d y]
  exact ortho_mul (turns (d z)).2.2 (ortho_mul (turns r).2.1 (turns (d x)).1)

theorem realizing_entries (x y z t : ℝ) : extract (realizing x y z t) = entries x y z t := by
  simp [-Complex.ofReal_cos,-Complex.ofReal_sin,extract,realizing,turn12,turn13,turn23,
    entries,Matrix.mul_apply,Fin.sum_univ_succ]
  repeat first | constructor | ring1

def representative (m : Mixing) := realizing (m 0) (m 1) (m 2) (m 3)

theorem representative_ortho (m : Mixing) : OrthoRows (representative m) :=
  realizing_ortho (m 0) (m 1) (m 2) (m 3)

theorem representative_entries (m : Mixing) : extract (representative m) = displayed m :=
  realizing_entries ..

theorem representative_sample (m : Mixing) : observe (extract (representative m)) = sample m := by
  rw [representative_entries]
  rfl

/-- A denominator-free identity, including the face where e3 equals one. -/
theorem full_equation {U : Full} (h : OrthoRows U) : Equation (observe (extract U)) := by
  let r := observe (extract U)
  let w := quartet (extract U)
  have f : Complex.normSq (U 0 0) = 1 - r.e3 - r.e2 := by
    simp only [r,observe,extract]
    linarith [row_squares h 0]
  have k : Complex.normSq (U 1 1) = 1 - r.mu1 - r.mu3 := by
    simp only [r,observe,extract]
    linarith [row_squares h 1]
  have s : 2 * w.re = r.e2 * (1 - r.mu1 - r.mu3) -
      (1 - r.e3 - r.e2) * r.mu1 - r.e3 * r.mu3 := by
    rw [← f,← k]
    exact full_quartet h
  have p : w.re ^ 2 + r.j ^ 2 = r.e3 * r.mu1 * ((1 - r.e3 - r.e2) * r.mu3) := by
    rw [← f]
    change w.re ^ 2 + w.im ^ 2 = _
    rw [sq,sq,← Complex.normSq_apply]
    simp only [w,r,observe,quartet,extract,Complex.normSq_mul,Complex.normSq_conj]
  have d := congrArg (fun v : ℝ => v ^ 2) s
  dsimp only at d
  change Equation r
  unfold Equation horizontal vertical product offset
  linear_combination (1-r.e3)^2 * (4 * p - d)

/-- The public feasibility test applies to every orthonormal matrix. -/
theorem full_feasible {U : Full} (h : OrthoRows U) : Feasible (observe (extract U)) := by
  have a := row_squares h 0
  have d := row_squares h 1
  have c : Complex.normSq (U 0 2) + Complex.normSq (U 1 2) + Complex.normSq (U 2 2) = 1 := by
    apply Complex.ofReal_injective
    simpa [Fin.sum_univ_succ,Complex.mul_conj,add_assoc] using orthogonal_columns h 2 2
  have nn (i j : Fin 3) := Complex.normSq_nonneg (U i j)
  have b : Complex.normSq (U 0 2) ≤ 1 := by linarith [nn 0 0,nn 0 1]
  rcases b.eq_or_lt with e | lt
  · have q : U 0 0 = 0 := Complex.normSq_eq_zero.mp (by linarith [nn 0 0,nn 0 1])
    have u : Complex.normSq (U 0 1) = 0 := by linarith [nn 0 0,nn 0 1]
    have v : Complex.normSq (U 1 2) = 0 := by linarith [nn 1 2,nn 2 2]
    refine Or.inr ⟨e,u,v,?_,nn 1 0,?_⟩
    · simp [observe,quartet,extract,q]
    change Complex.normSq (U 1 0) ≤ 1
    linarith [nn 1 1,nn 1 2]
  refine Or.inl ⟨⟨nn 0 2,lt,⟨nn 0 1,?_⟩,nn 1 2,?_⟩,full_equation h⟩
  · change Complex.normSq (U 0 1) ≤ 1 - Complex.normSq (U 0 2)
    linarith [nn 0 0]
  change Complex.normSq (U 1 2) ≤ 1 - Complex.normSq (U 0 2)
  linarith [nn 2 2]

theorem full_image_iff (r : Reading) :
    (∃ U, OrthoRows U ∧ observe (extract U) = r) ↔ Feasible r := by
  constructor
  · rintro ⟨U,h,rfl⟩
    exact full_feasible h
  intro f
  obtain ⟨m,h⟩ := (feasible_iff r).mpr f
  exact ⟨representative m,representative_ortho m,(representative_sample m).trans h.2⟩

theorem full_match_iff {U : Full} (h : OrthoRows U) (m : Mixing) :
    Matches (observe (extract U)) m ↔ Chart m ∧ FullRelated (representative m) U := by
  rw [← full_observe_iff (representative_ortho m) h,representative_sample]
  rfl

theorem full_representative {U : Full} (h : OrthoRows U) :
    ∃ m, Chart m ∧ FullRelated (representative m) U := by
  obtain ⟨m,k⟩ := (feasible_iff _).mpr (full_feasible h)
  exact ⟨m,(full_match_iff h m).mp k⟩

def fullConj (U : Full) : Full := Matrix.of fun i j => conj (U i j)

theorem conj_ortho {U : Full} (h : OrthoRows U) : OrthoRows (fullConj U) := by
  intro i j
  simpa [fullConj,apply_ite] using congrArg (starRingEnd ℂ) (h i j)

theorem observe_conj (U : Full) : observe (extract (fullConj U)) =
    withJ (observe (extract U)) (-(observe (extract U)).j) := by
  have k : quartet (extract (fullConj U)) = conj (quartet (extract U)) := by
    simp [quartet,extract,fullConj]
  apply reading_eq
  · simp [withJ,observe,extract,fullConj]
  · simp [withJ,observe,extract,fullConj]
  · simp [withJ,observe,extract,fullConj]
  · simp [withJ,observe,extract,fullConj]
  simp [observe,withJ,k]

/-- Column labels and row labels are fixed. Only the four squared moduli
are compared, so this test ignores the signed coordinate. -/
theorem full_unsigned {U V : Full} (h : OrthoRows U) (g : OrthoRows V) :
    (∃ a, observe (extract V) = withJ (observe (extract U)) a) ↔
      FullRelated V U ∨ FullRelated V (fullConj U) := by
  rw [← full_observe_iff g h,← full_observe_iff g (conj_ortho h),observe_conj]
  constructor
  · rintro ⟨a,e⟩
    have f := full_feasible g
    rw [e] at f
    rcases (compatible_signs (full_feasible h) a).mp f with p|p
    · rw [p] at e
      exact Or.inl e
    rw [p] at e
    exact Or.inr e
  rintro (e|e)
  · exact ⟨(observe (extract U)).j,e⟩
  exact ⟨-(observe (extract U)).j,e⟩

theorem conjugate_iff {U : Full} (h : OrthoRows U) :
    FullRelated U (fullConj U) ↔ (observe (extract U)).j = 0 := by
  rw [← full_observe_iff h (conj_ortho h),observe_conj]
  constructor
  · intro e
    have k : (observe (extract U)).j = -(observe (extract U)).j := congrArg Reading.j e
    linarith
  intro e
  apply reading_eq <;> simp [withJ,e]

theorem zero_phase_witness {r : Reading} (f : Feasible r) (e : r.j = 0) :
    ∃ m, Matches r m ∧ sin (m 3) = 0 := by
  by_cases a : Identifying r
  · obtain ⟨m,h⟩ := (feasible_iff _).mpr f
    have k := (strength_iff h.1.1 h.1.2.1 h.1.2.2.1).mpr ((fit_identifying h).mp a)
    exact ⟨m,h,(mul_eq_zero.mp ((slots h).2.2.2.2.symm.trans e)).resolve_left (ne_of_gt k)⟩
  obtain ⟨m,h,d⟩ := singular_phases f a phase_zero
  exact ⟨m,h,by rw [d,sin_zero]⟩

theorem conj_representative {m : Mixing} (e : sin (m 3) = 0) :
    fullConj (representative m) = representative m := by
  have mult (U V : Full) : fullConj (U * V) = fullConj U * fullConj V := by
    ext i j
    simp [fullConj, Matrix.mul_apply]
  have a (x : ℝ) : fullConj (turn12 (cos x) (sin x)) = turn12 (cos x) (sin x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin,fullConj,turn12]
  have b (x t : ℝ) : fullConj (turn13 (cos x) (↑(sin x) * ↑(cos t))) =
      turn13 (cos x) (↑(sin x) * ↑(cos t)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin,fullConj,turn13]
  have c (x : ℝ) : fullConj (turn23 (cos x) (sin x)) = turn23 (cos x) (sin x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos,-Complex.ofReal_sin,fullConj,turn23]
  rw [representative,realizing,mult,mult,a,c,e,Complex.ofReal_zero,zero_mul,sub_zero,b]

/-- Vanishing signed invariant is equivalent to existence of a real matrix
in the class. A real representative is specified by entrywise conjugation. -/
theorem real_class_iff {U : Full} (h : OrthoRows U) :
    (∃ V, FullRelated V U ∧ fullConj V = V) ↔ (observe (extract U)).j = 0 := by
  constructor
  · rintro ⟨V,⟨a,p,ha,hp,rfl⟩,e⟩
    have k := observe_conj V
    rw [e] at k
    have z : (observe (extract V)).j = -(observe (extract V)).j := congrArg Reading.j k
    have w : extract (act V a p) = rephase (extract V) (a 0) (a 1) (p 0) (p 1) (p 2) := rfl
    rw [w,observe_rephase _ (ha 0) (ha 1) (hp 0) (hp 1) (hp 2)]
    linarith
  intro e
  obtain ⟨m,t,s⟩ := zero_phase_witness (full_feasible h) e
  exact ⟨representative m,((full_match_iff h m).mp t).2,conj_representative s⟩


end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
