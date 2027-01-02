import RecognitionPhysics.Derivation.ConstantsOfNature.MixingBranches

/-! # The five displayed entries of a supplied orthonormal matrix

The allowed action multiplies each row and each column by an independent
unit complex number. Both matrices are inputs. No choice of the unlisted
entries, or assumption that a listed entry is nonzero, is built into the test.
-/


namespace RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing

open ParameterObservables Real
open scoped Real ComplexConjugate
noncomputable section

open scoped Matrix

abbrev Full := Matrix (Fin 3) (Fin 3) ℂ

def extract (U : Full) : Entries := ⟨U 0 0, U 0 1, U 0 2, U 1 0, U 1 2⟩

def OrthoRows (U : Full) : Prop :=
  ∀ i j, ∑ k, U i k * conj (U j k) = if i = j then 1 else 0

def UnitPhases (a : Fin 3 → ℂ) : Prop := ∀ i, Complex.normSq (a i) = 1

def act (U : Full) (a p : Fin 3 → ℂ) : Full := Matrix.of fun i j => a i * U i j * p j

def FullRelated (U V : Full) : Prop := ∃ a p, UnitPhases a ∧ UnitPhases p ∧ act U a p = V

theorem orthogonal_columns {U : Full} (h : OrthoRows U) (i j : Fin 3) :
    ∑ k, U k i * conj (U k j) = if i = j then 1 else 0 := by
  have e : U * Uᴴ = 1 := by
    ext i j
    simpa [Matrix.mul_apply,Matrix.one_apply] using h i j
  have k : Uᴴ * U = 1 := mul_eq_one_comm.mp e
  have t := congrArg (fun W : Full => W j i) k
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm, eq_comm] using t

theorem act_ortho {U : Full} (h : OrthoRows U) {a p : Fin 3 → ℂ}
    (ha : UnitPhases a) (hp : UnitPhases p) : OrthoRows (act U a p) := by
  intro i j
  calc
    _ = a i * conj (a j) * (∑ k, U i k * conj (U j k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change a i * U i k * p k * conj (a j * U j k * p k) = _
      calc
        _ = a i * conj (a j) * (U i k * conj (U j k)) * (p k * conj (p k)) := by
          simp only [map_mul]
          ring
        _ = _ := by rw [Complex.mul_conj,hp k,Complex.ofReal_one,mul_one]
    _ = _ := by
      rw [h]
      by_cases e : i = j
      · simp [e,Complex.mul_conj,ha j]
      simp [e]

theorem vector_phase {ι : Type*} (x y : ι → ℂ)
    (g : ∀ i j, x i * conj (x j) = y i * conj (y j)) :
    ∃ b : ℂ, Complex.normSq b = 1 ∧ ∀ i, x i * b = y i := by
  have h (i : ι) : Complex.normSq (x i) = Complex.normSq (y i) := by
    simpa only [Complex.mul_conj,Complex.ofReal_inj] using g i i
  by_cases e : ∃ i, x i ≠ 0
  · obtain ⟨i,hi⟩ := e
    obtain ⟨b,hb,r⟩ := phase_factor (h i)
    refine ⟨b,hb,?_⟩
    intro j
    obtain ⟨c,_,s,t⟩ := joint_phase (h i) (h j) (g i j)
    rw [mul_left_cancel₀ hi (r.trans s.symm),t]
  push Not at e
  refine ⟨1,map_one _,?_⟩
  intro i
  have z := h i
  simp [e] at z
  simp [e, Complex.normSq_eq_zero.mp z.symm]

/-- The orthogonal rows fix both the modulus of the missing middle
entry and its product with the conjugate entry immediately above it.
If the upper entry vanishes the whole column can still change phase. -/
theorem middle_column {U V : Full} (h : OrthoRows U) (g : OrthoRows V)
    (e : extract U = extract V) :
    ∃ q : ℂ, Complex.normSq q = 1 ∧ U 1 1 * q = V 1 1 ∧ U 0 1 * q = V 0 1 := by
  have h00 : U 0 0 = V 0 0 := congrArg Entries.e1 e
  have h01 : U 0 1 = V 0 1 := congrArg Entries.e2 e
  have h02 : U 0 2 = V 0 2 := congrArg Entries.e3 e
  have h10 : U 1 0 = V 1 0 := congrArg Entries.mu1 e
  have h12 : U 1 2 = V 1 2 := congrArg Entries.mu3 e
  have s (j : Fin 3) := (h 1 j).trans (g 1 j).symm
  apply joint_phase
  · simpa [Fin.sum_univ_succ,h10,h12,Complex.mul_conj] using s 1
  · rw [h01]
  simpa [Fin.sum_univ_succ,h10,h12,h00,h02] using s 0

theorem last_row {U V : Full} (h : OrthoRows U) (g : OrthoRows V)
    (x : ∀ i, U 0 i = V 0 i) (y : ∀ i, U 1 i = V 1 i) :
    ∃ b : ℂ, Complex.normSq b = 1 ∧ ∀ i, U 2 i * b = V 2 i := by
  apply vector_phase
  intro i j
  have k := (orthogonal_columns h i j).trans (orthogonal_columns g i j).symm
  simpa [Fin.sum_univ_succ,x,y] using k

theorem full_trans {U V W : Full} (e : FullRelated U V) (f : FullRelated V W) :
    FullRelated U W := by
  obtain ⟨a,p,ha,hp,rfl⟩ := e
  obtain ⟨b,q,hb,hq,rfl⟩ := f
  refine ⟨fun i => b i * a i, fun j => p j * q j, ?_, ?_, ?_⟩
  · intro i
    simp [ha i,hb i]
  · intro i
    simp [hp i,hq i]
  ext i j
  simp [act,mul_assoc]

theorem extract_match {U V : Full} (h : OrthoRows U) (g : OrthoRows V)
    (e : extract U = extract V) : FullRelated U V := by
  obtain ⟨q,hq,s,t⟩ := middle_column h g e
  let p : Fin 3 → ℂ := ![1,q,1]
  have hp : UnitPhases p := by intro i; fin_cases i <;> simp [p,hq]
  let W := act U (fun _ => 1) p
  have w : OrthoRows W := act_ortho h (fun _ => map_one _) hp
  have r0 (j : Fin 3) : W 0 j = V 0 j := by
    fin_cases j
    · simpa [W,act,p] using (show U 0 0 = V 0 0 from congrArg Entries.e1 e)
    · simpa [W,act,p] using t
    simpa [W,act,p] using (show U 0 2 = V 0 2 from congrArg Entries.e3 e)
  have r1 (j : Fin 3) : W 1 j = V 1 j := by
    fin_cases j
    · simpa [W,act,p] using (show U 1 0 = V 1 0 from congrArg Entries.mu1 e)
    · simpa [W,act,p] using s
    simpa [W,act,p] using (show U 1 2 = V 1 2 from congrArg Entries.mu3 e)
  obtain ⟨b,hb,r2⟩ := last_row w g r0 r1
  refine full_trans (V := W) ⟨_,_,fun _ => map_one _,hp,rfl⟩
    ⟨![1,1,b],fun _ => 1,?_,fun _ => map_one _,?_⟩
  · intro i
    fin_cases i <;> simp [hb]
  ext i j
  fin_cases i
  · simpa [act] using r0 j
  · simpa [act] using r1 j
  simpa [act,mul_comm] using r2 j

/-- Rephasing the five entries suffices for the entire matrix, with
orthonormal rows on both sides. -/
theorem full_iff {U V : Full} (h : OrthoRows U) (g : OrthoRows V) :
    FullRelated U V ↔ Related (extract U) (extract V) := by
  constructor
  · rintro ⟨a,p,ha,hp,rfl⟩
    exact ⟨a 0,a 1,p 0,p 1,p 2,ha 0,ha 1,hp 0,hp 1,hp 2,rfl⟩
  rintro ⟨a,b,p,q,r,ha,hb,hp,hq,hr,e⟩
  let u : Fin 3 → ℂ := ![a,b,1]
  let v : Fin 3 → ℂ := ![p,q,r]
  have hu : UnitPhases u := by intro i; fin_cases i <;> simp [u,ha,hb]
  have hv : UnitPhases v := by intro i; fin_cases i <;> simp [v,hp,hq,hr]
  exact full_trans ⟨u,v,hu,hv,rfl⟩ (extract_match (act_ortho h hu hv) g e)

theorem completion_readings {m n : Mixing} {U V : Full} (h : OrthoRows U) (g : OrthoRows V)
    (x : extract U = displayed m) (y : extract V = displayed n) :
    sample m = sample n ↔ FullRelated U V := by
  rw [full_iff h g,x,y,sample_iff_related]

theorem row_squares {U : Full} (h : OrthoRows U) (i : Fin 3) :
    Complex.normSq (U i 0) + Complex.normSq (U i 1) + Complex.normSq (U i 2) = 1 := by
  apply Complex.ofReal_injective
  simpa [Fin.sum_univ_succ,Complex.mul_conj,add_assoc] using h i i

theorem full_quartet {U : Full} (h : OrthoRows U) :
    2 * (quartet (extract U)).re = Complex.normSq (U 0 1) * Complex.normSq (U 1 1) -
      Complex.normSq (U 0 0) * Complex.normSq (U 1 0) -
      Complex.normSq (U 0 2) * Complex.normSq (U 1 2) := by
  let w (j : Fin 3) := U 0 j * conj (U 1 j)
  have e : w 0 + (w 1 + w 2) = 0 := by simpa [w,Fin.sum_univ_succ] using h 0 1
  have d : w 2 + w 0 = -w 1 := by linear_combination e
  have g (x y : ℂ) : Complex.normSq (x+y) = Complex.normSq x + Complex.normSq y +
      2 * (x * conj y).re := by
    simp [Complex.normSq_apply]
    ring
  have l := g (w 2) (w 0)
  have q : w 2 * conj (w 0) = quartet (extract U) := by
    simp [w,quartet,extract]
    ring
  rw [d,Complex.normSq_neg,q] at l
  simp only [w,Complex.normSq_mul,Complex.normSq_conj] at l
  linarith

/-- A direct test on matrices with orthonormal rows. There is no
assumption of a parametrization by three angles and a phase. -/
theorem full_observe_iff {U V : Full} (h : OrthoRows U) (g : OrthoRows V) :
    observe (extract U) = observe (extract V) ↔ FullRelated U V := by
  rw [full_iff h g]
  constructor
  · intro e
    have b : Complex.normSq (U 0 2) = Complex.normSq (V 0 2) := congrArg Reading.e3 e
    have a : Complex.normSq (U 0 1) = Complex.normSq (V 0 1) := congrArg Reading.e2 e
    have c : Complex.normSq (U 1 2) = Complex.normSq (V 1 2) := congrArg Reading.mu3 e
    have d : Complex.normSq (U 1 0) = Complex.normSq (V 1 0) := congrArg Reading.mu1 e
    have f : Complex.normSq (U 0 0) = Complex.normSq (V 0 0) := by
      linarith [row_squares h 0,row_squares g 0]
    have k : Complex.normSq (U 1 1) = Complex.normSq (V 1 1) := by
      linarith [row_squares h 1,row_squares g 1]
    refine (related_iff ..).mpr ⟨f,a,b,d,c,Complex.ext ?_ (congrArg Reading.j e)⟩
    apply mul_left_cancel₀ (two_ne_zero (α := ℝ))
    rw [full_quartet h,full_quartet g,f,a,b,c,d,k]
  rintro ⟨a,b,p,q,r,ha,hb,hp,hq,hr,e⟩
  rw [← e, observe_rephase _ ha hb hp hq hr]


end
end RecognitionPhysics.Derivation.ConstantsOfNature.ObservableMixing
