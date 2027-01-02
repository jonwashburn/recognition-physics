import RecognitionPhysics.Derivation.Quantum.SharpCoherenceExact

/-! # Every overlap in the closed unit disk occurs -/

namespace RecognitionPhysics.Derivation.Quantum.SharpCoherence

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open SharpDephasing SharpUpdate SharpRate UnitaryStep Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {I O A B : Type} [Fintype I] [Fintype O] [Fintype A] [Fintype B]

variable [DecidableEq I] [DecidableEq O] {P : Matrix I I ℂ}
  {E F : Matrix I O ℂ} {a b : A → ℂ} {K : A → Matrix O I ℂ}

omit [DecidableEq I] in
theorem corner_of_coefficients (hP : P.IsHermitian) {J : A → Matrix I I ℂ}
    (ha : Normalized a) (hj : ∀ i, J i = a i • P) : Corner J P := by
  intro X
  have h (i : A) : J i * X * (J i)ᴴ = (a i * star (a i)) • (P * X * P) := by
    rw [hj,conjTranspose_smul,hP.eq, Matrix.smul_mul, Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  unfold Normalized at ha
  simp only [krausReport,h,← Finset.sum_smul,ha,one_smul]

theorem realize (hP : P.IsHermitian) (h : Frame P E F)
    (ha : Normalized a) (hb : Normalized b)
    (hk : ∀ i, K i = a i • (Eᴴ * P) + b i • (Fᴴ * (1-P))) : Realizes P K E F := by
  refine ⟨h.1,corner_of_coefficients hP ha ?_,corner_of_coefficients (isHermitian_one.sub hP) hb ?_⟩
  · intro i
    rw [select,hk,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,h.2.1,h.2.2.2.2,smul_zero,add_zero]
  · intro i
    rw [select,hk,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,h.2.2.1,h.2.2.2.1,smul_zero,zero_add]

def sample (P : Matrix I I ℂ) (E F : Matrix I O ℂ) (z : ℂ) (i : Bool) :=
  if i then z • (Eᴴ * P) + Fᴴ * (1-P) else
    (Real.sqrt (1-‖z‖^2) : ℂ) • (Eᴴ * P)

theorem disk (hP : P.IsHermitian) (hp : P * P = P) (h : Frame P E F)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    Realizes P (sample P E F z) E F ∧ Form P (sample P E F z) ‖z‖ := by
  let a : Bool → ℂ := fun i => if i then z else (Real.sqrt (1-‖z‖^2) : ℂ)
  let b : Bool → ℂ := fun i => if i then 1 else 0
  have ha : Normalized a := by
    have hx : 0 ≤ 1-‖z‖^2 := by nlinarith [norm_nonneg z]
    simp only [Normalized,Fintype.sum_bool,a,ite_true,Bool.false_eq_true,ite_false,
      Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hx, Complex.ofReal_sub,Complex.ofReal_one]
    ring
  have hb : Normalized b := by simp [Normalized,b]
  have he : overlap a b = z := by simp [overlap,a,b]
  have hk (i : Bool) :
      sample P E F z i = a i • (Eᴴ * P) + b i • (Fᴴ * (1-P)) := by
    cases i <;> simp [a,b,sample]
  have hf := form_of_factor hP hp h ha hb hk
  rw [he] at hf
  exact ⟨realize hP h ha hb hk,hf⟩

theorem same_frame (hP : P.IsHermitian) (hp : P * P = P) : Frame P P (1-P) := by
  have ha : P * (1-P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one,hp,sub_self]
  have hb : (1-P) * P = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hp,sub_self]
  simp only [Frame,hP.eq,conjTranspose_sub,conjTranspose_one,hp,complement_square hp,ha,hb]
  simp


/-- Every admissible value occurs for the very same two selectors. -/
theorem range (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Frame P E F) (t : ℝ) :
    (∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (K : A → Matrix O I ℂ),
      Realizes P K E F ∧ IsLeast (rates K) t) ↔ 0 ≤ t ∧ t ≤ 1/2 := by
  constructor
  · rintro ⟨A,fa,da,K,hk,ht⟩
    obtain ⟨r,hr⟩ := classify hP hp hn ho hk
    rw [ht.unique (least_error hP hp hn ho hr)]
    constructor <;> linarith [hr.1,hr.2.1]
  · rintro ⟨ht,hu⟩
    have he : ‖((1-2*t : ℝ) : ℂ)‖ = 1-2*t := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    obtain ⟨hk,hf⟩ := disk hP hp h (he.le.trans (by linarith))
    refine ⟨Bool,inferInstance,inferInstance,_,hk,?_⟩
    have ha := least_error hP hp hn ho hf
    rw [he,show (1-(1-2*t))/2 = t by ring] at ha
    exact ha

def branchSum (K : A → Matrix O I ℂ) (E F : Matrix I O ℂ) :=
  Sum.elim (select E K) (select F K)

theorem sum_report (h : Realizes P K E F) (hP : P.IsHermitian) (X : Matrix I I ℂ) :
    krausReport (branchSum K E F) X = krausReport (dephase P) X := by
  rw [krausReport,Fintype.sum_sum_type]
  change krausReport (select E K) X + krausReport (select F K) X = _
  rw [h.2.1,h.2.2,dephase_report hP]

/-- Once the two branches are summed, the least error is always one half. -/
theorem discarded [DecidableEq A] (hP : P.IsHermitian) (hp : P * P = P)
    (hn : P ≠ 0) (ho : P ≠ 1) (h : Realizes P K E F) :
    KrausTracePreserving (branchSum K E F) ∧ IsLeast (rates (branchSum K E F)) (1/2) := by
  have hf : Form P (branchSum K E F) 0 := by
    exact ⟨le_rfl,zero_le_one,1,by simp,fun X => by simp [reduced,sum_report h hP]⟩
  simpa only [sub_zero] using And.intro (trace_preserving h.2.1 h.2.2 hp)
    (least_error hP hp hn ho hf)


/-- If one projection is zero, simply summing the selected outputs
    recovers the state and every finite reference. -/
theorem trivial_case [DecidableEq A] (he : P = 0 ∨ P = 1) (h : Realizes P K E F) :
    FullRecoveryTarget K := by
  let R : Fin 2 → Matrix I O ℂ := ![E,F]
  have hr : KrausTracePreserving R := by simpa [KrausTracePreserving,R,Fin.sum_univ_two] using h.1
  have hi (X : Matrix I I ℂ) : krausReport R (krausReport K X) = X := by
    have hs (T : Matrix I O ℂ) :
        T * krausReport K X * Tᴴ = krausReport (select T K) X := by
      simp only [select,krausReport,Matrix.mul_sum,Matrix.sum_mul,conjTranspose_mul,Matrix.mul_assoc]
    rw [show krausReport R (krausReport K X) = krausReport (select E K) X +
        krausReport (select F K) X by
      rw [← hs, ← hs]
      simp only [krausReport,R,Fin.sum_univ_two,Matrix.cons_val_zero, Matrix.cons_val_one],
      h.2.1,h.2.2]
    rcases he with he|he <;> simp [he]
  exact ⟨2,R,hr,hi,reference_leftInverse K R hi⟩

/-- Selection in a direct sum of two copies of the input space. -/
def coordinate (I : Type) [DecidableEq I] (b : Bool) : Matrix I (I × Bool) ℂ :=
  Matrix.of fun i p => if p.2 = b then (1 : Matrix I I ℂ) i p.1 else 0

theorem coordinate_mul (b c : Bool) :
    coordinate I b * (coordinate I c)ᴴ = if b = c then 1 else 0 := by
  ext i j
  cases b <;> cases c <;>
    simp [coordinate,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply] <;> split <;> split <;> first | rfl | grind

theorem coordinate_complete (I : Type) [DecidableEq I] [Fintype I] :
    (coordinate I true)ᴴ * coordinate I true +
    (coordinate I false)ᴴ * coordinate I false = 1 := by
  ext ⟨i,b⟩ ⟨j,c⟩
  cases b <;> cases c <;>
    simp [coordinate,Matrix.mul_apply,Matrix.one_apply] <;> split <;> split <;> first | rfl | grind

theorem coordinate_frame (P : Matrix I I ℂ) :
    Frame P (coordinate I true) (coordinate I false) := by
  refine ⟨coordinate_complete I,?_⟩
  simp only [← Matrix.mul_assoc,coordinate_mul]
  simp

end
end RecognitionPhysics.Derivation.Quantum.SharpCoherence
