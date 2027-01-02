import RecognitionPhysics.Derivation.Quantum.SharpCoherenceUpper
import RecognitionPhysics.Derivation.Quantum.ErasedDecision

/-! # The two opposite signs give a matching obstruction -/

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

variable [DecidableEq I] [DecidableEq O] [DecidableEq A] [DecidableEq B]
  {P : Matrix I I ℂ} {K : A → Matrix O I ℂ} {R : B → Matrix I O ℂ} {r t : ℝ}

def extendOne (X : Matrix I I ℂ) :=
  X.submatrix (fun p : I × Fin 1 => p.1) (fun p : I × Fin 1 => p.1)

theorem report_one (K : A → Matrix O I ℂ) (X : Matrix I I ℂ) :
    krausReport (referenceKraus K 1) (extendOne X) = extendOne (krausReport K X) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  exact congrFun (congrFun (reference_slice K 1 (extendOne X) u v) i) j

theorem event_bound (h : Recovers K R t) {X F : Matrix I I ℂ}
    (hx : IsDensity X) (hf : IsBinaryEffect F) :
    |effectProbability R (krausReport K X) F - (F * X).trace.re| ≤ t := by
  have ht : IsDensity (extendOne X) :=
    ⟨hx.1.submatrix _,by simpa [extendOne,trace,Fintype.sum_prod_type] using hx.2⟩
  have he : 1 - extendOne F = extendOne (1-F) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [extendOne, Matrix.one_apply,Subsingleton.elim u v]
  have hu : IsBinaryEffect (extendOne F) := ⟨hf.1.submatrix _,he.symm ▸ hf.2.submatrix _⟩
  have hi := h.2 1 _ ht _ hu
  have htr (Y : Matrix I I ℂ) : (extendOne F * extendOne Y).trace = (F * Y).trace := by
    simp [extendOne,trace,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [report_one,report_one,htr,htr] at hi
  exact hi

omit [DecidableEq A] [DecidableEq B] in
theorem gap {X Y F : Matrix I I ℂ} (h : Form P K r) (hr : KrausTracePreserving R)
    (hx : IsDensity X) (hy : IsDensity Y) (hf : IsBinaryEffect F)
    (he : krausReport (dephase P) X = krausReport (dephase P) Y) :
    effectProbability R (krausReport K X) F - effectProbability R (krausReport K Y) F ≤ r := by
  obtain ⟨hp,_,V,hv,hk⟩ := h
  have dens (Z : Matrix I I ℂ) (hz : IsDensity Z) : IsDensity (V * Z * Vᴴ) :=
    ⟨hz.1.mul_mul_conjTranspose_same V,by rw [trace_mul_cycle,hv,Matrix.one_mul,hz.2]⟩
  have hu := (effectProbability_bounds R hr (dens X hx) hf).2
  have hl := (effectProbability_bounds R hr (dens Y hy) hf).1
  have ha (Z M : Matrix O O ℂ) :
      effectProbability R (Z + r • M) F =
        effectProbability R Z F + r * effectProbability R M F := by
    simp only [effectProbability,krausReport,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
      Matrix.smul_mul,Finset.sum_add_distrib,← Finset.smul_sum,trace_add,trace_smul,
      Complex.add_re,Complex.smul_re,smul_eq_mul]
  rw [hk,hk,reduced,reduced,he]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,ha]
  linarith only [mul_le_mul_of_nonneg_left (sub_le_sub hu hl) hp]


theorem lower (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Form P K r) (ht : Recovers K R t) : (1-r)/2 ≤ t := by
  obtain ⟨X,Y,hx,hy,hxy,he⟩ := ErasedDecision.erased_pair hP hp hn ho
  obtain ⟨hf,hg,hu,hv⟩ := ErasedDecision.best_decision hx hxy
  have hF : IsBinaryEffect X := ⟨hf,hg⟩
  have hX : IsDensity X := ⟨hx.positive,hx.trace_one⟩
  have hY : IsDensity Y := ⟨hy.positive,hy.trace_one⟩
  have hd := gap h ht.1 hX hY hF he
  have hl := (abs_le.mp (event_bound ht hX hF)).1
  have hr := (abs_le.mp (event_bound ht hY hF)).2
  rw [hu,Complex.one_re] at hl
  rw [hv,Complex.zero_re] at hr
  linarith only [hd,hl,hr]

omit [DecidableEq I] in
theorem inhabited (hn : P ≠ 0) : Nonempty I := by
  obtain ⟨i,_,_⟩ := entry_ne_zero hn
  exact ⟨i⟩

/-- Exact least event error. One decoder handles every finite reference,
    whereas the obstruction already occurs with no extra information. -/
theorem least_error (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Form P K r) : IsLeast (rates K) ((1-r)/2) := by
  letI := inhabited hn
  refine ⟨achievable hP hp h,?_⟩
  rintro t ⟨B,fb,db,R,hr⟩
  exact lower hP hp hn ho h hr

theorem coherence_unique (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Form P K r) (h' : Form P K t) : r = t := by
  have he := (least_error hP hp hn ho h).unique (least_error hP hp hn ho h')
  linarith

theorem recovery_iff (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Form P K r) : FullRecoveryTarget K ↔ r = 1 := by
  constructor
  · rintro ⟨n,R,hr,_,hi⟩
    have hh : Recovers K R 0 := by
      refine ⟨hr,?_⟩
      intro d X _ F _
      rw [hi,sub_self,abs_zero]
    linarith only [lower hP hp hn ho h hh,h.2.1]
  · rintro rfl
    letI := inhabited hn
    obtain ⟨n,R,hr,he⟩ := decode h
    have hd (X : Matrix I I ℂ) : krausReport R (krausReport K X) = X := by simp [he,reduced]
    exact ⟨n,R,hr,hd,reference_leftInverse K R hd⟩

/-- Sharp selective laws fix one coherence modulus and an exact recovery
    budget for the channel that precedes selection. -/
theorem selective_recovery (hP : P.IsHermitian) (hp : P * P = P)
    (hn : P ≠ 0) (ho : P ≠ 1) {E F : Matrix I O ℂ} (h : Realizes P K E F) :
    KrausTracePreserving K ∧ ∃! r : ℝ, Form P K r ∧
      IsLeast (rates K) ((1-r)/2) ∧ (FullRecoveryTarget K ↔ r = 1) := by
  obtain ⟨r,hr⟩ := classify hP hp hn ho h
  exact ⟨complete h hp,r,⟨hr,least_error hP hp hn ho hr,recovery_iff hP hp hn ho hr⟩,
    fun _ ht => coherence_unique hP hp hn ho ht.1 hr⟩

theorem interpolation_iff {J : A → Matrix I I ℂ}
    (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Form P J r) : (∃ H W, Interpolation J H W) ↔ r = 1 := by
  constructor
  · rintro ⟨_,_,hw⟩
    exact (recovery_iff hP hp hn ho h).mp hw.2.1.recovers
  · rintro rfl
    obtain ⟨_,_,V,hv,he⟩ := h
    exact (implements_of_report hv (show ∀ X, krausReport J X = V * X * Vᴴ by
      intro X; simp [he,reduced])).interpolation

end
end RecognitionPhysics.Derivation.Quantum.SharpCoherence
