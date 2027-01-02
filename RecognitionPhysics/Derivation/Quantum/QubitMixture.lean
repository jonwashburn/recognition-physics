import RecognitionPhysics.Derivation.Quantum.QubitFrontier

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

/-- A Hilbert-Schmidt orthogonal basis of qubit unitaries. -/
structure Quartet (U : Fin 4 → Q) : Prop where
  unitary : ∀ i, (U i)ᴴ * U i = 1
  orthogonal : ∀ i j, i ≠ j → ((U i)ᴴ * U j).trace = 0

theorem flip {U : Q} (h : Uᴴ * U = 1) : U * Uᴴ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h

theorem resolution {U : Fin 4 → Q} (h : Quartet U) (a b c d : Fin 2) :
    ∑ i, U i a b * star (U i c d) = (if (a,b) = (c,d) then (2 : ℂ) else 0) := by
  let V : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ := fun z i => U i z.1 z.2
  have hV : Vᴴ * V = (2 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    have htr : (Vᴴ * V) i j = ((U i)ᴴ * U j).trace := by
      simp only [Matrix.mul_apply,conjTranspose_apply,V,Fintype.sum_prod_type,
        Matrix.trace,diag_apply]
      rw [Finset.sum_comm]
    rw [htr, Matrix.smul_apply, Matrix.one_apply]
    split
    · subst j; simp [h.unitary]
    · simp [h.orthogonal i j ‹_›]
  have hw : ((2 : ℂ)⁻¹ • Vᴴ) * V = 1 := by
    rw [Matrix.smul_mul,hV,inv_smul_smul₀ (by norm_num)]
  have hz : V * ((2 : ℂ)⁻¹ • Vᴴ) = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simp))).mp hw
  rw [Matrix.mul_smul] at hz
  have hh := congrArg (fun M => (2 : ℂ) • M) hz
  simp only [smul_inv_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at hh
  change (V * Vᴴ) (a,b) (c,d) = _
  rw [hh,Matrix.smul_apply,Matrix.one_apply]
  split <;> simp

def turn (U X : Q) := U * X * Uᴴ

theorem twirl {U : Fin 4 → Q} (h : Quartet U) (X : Q) :
    ∑ i, turn (U i) X = (2*X.trace) • (1 : Q) := by
  ext a c
  have m (b d : Fin 2) :
      ∑ i, U i a b * X b d * star (U i c d) =
        X b d * (if (a,b) = (c,d) then 2 else 0) := by
    rw [← resolution h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [turn,Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [show ∀ d : Fin 2, (∑ i, ∑ b, U i a b * X b d * star (U i c d)) =
      ∑ b, X b d * (if (a,b) = (c,d) then 2 else 0)
    from fun d => by rw [Finset.sum_comm]; simp_rw [m]]
  by_cases he : a = c <;> simp [Matrix.trace,he,Fin.sum_univ_two]
  ring

theorem energy_move (A B X : Q) (ha : Aᴴ * A = 1) (hb : B * Bᴴ = 1) :
    energy (A * X * B) = energy X := by
  have he : (A * X * B)ᴴ * (A * X * B) = Bᴴ * (Xᴴ * ((Aᴴ * A) * X)) * B := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [energy,he,ha,one_mul,trace_mul_cycle,hb,Matrix.one_mul,energy]

def step (U : Q) (j : Bool) := turn U (qubitTests j)

theorem energy_step {U : Q} (h : Uᴴ * U = 1) (j : Bool) : energy (step U j) = 2 := by
  rw [step, turn, energy_move _ _ _ h (by simp [h]), energy, (tests_sharp.hermitian j).eq,
    tests_sharp.involution j]
  simp

theorem energy_pair (X Y : Q) :
    energy (X + Y) + energy (X - Y) = 2 * energy X + 2 * energy Y := by
  simp only [energy,conjTranspose_add,conjTranspose_sub,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re]
  ring


theorem pair_step {U V : Q} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hz : (Uᴴ * V).trace = 0) :
    energy (step U false + step V false) + energy (step U true + step V true) ≤ 8 := by
  let H := Uᴴ * V
  have hm : energy H = 2 := by
    have hh : Hᴴ * H = Vᴴ * (U * Uᴴ) * V := by simp [H,Matrix.mul_assoc]
    simp [energy,hh,flip hu,hv]
  have hc (j : Bool) : energy (step U j - step V j) =
      4 * energy (readout j * H - H * readout j) := by
    have ht := energy_move Uᴴ V (step U j - step V j) (by simp [flip hu]) (flip hv)
    have he : Uᴴ * (step U j - step V j) * V =
        (2 : ℂ) • (readout j * H - H * readout j) := by
      have hl : Uᴴ * step U j * V = (Uᴴ * U) * qubitTests j * H := by
        simp only [step,turn,H,Matrix.mul_assoc]
      have hr : Uᴴ * step V j * V = H * qubitTests j * (Vᴴ * V) := by
        simp only [step,turn,H,Matrix.mul_assoc]
      rw [Matrix.mul_sub,Matrix.sub_mul,hl,hr,hu,hv,Matrix.one_mul,Matrix.mul_one]
      simp only [readout,positiveProjection,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_add,
        Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,smul_sub,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
      abel
    rw [← ht,he]
    norm_num [energy, Matrix.smul_mul, Matrix.mul_smul]
    ring
  have hg := gap_one H hz
  rw [one_mul,hm,penalty,Fintype.sum_bool] at hg
  have hi (j : Bool) := energy_pair (step U j) (step V j)
  simp_rw [energy_step hu,energy_step hv,hc,readout] at hi
  linarith only [hi false,hi true,hg]

theorem tests_zero (j : Bool) : (qubitTests j).trace = 0 := by
  cases j <;> norm_num [qubitTests,qubitZ,qubitX,trace,Fin.sum_univ_two]

theorem step_zero {U : Q} (h : Uᴴ * U = 1) (j : Bool) : (step U j).trace = 0 := by
  rw [step,turn,trace_mul_cycle,h,Matrix.one_mul,tests_zero]

theorem step_hermitian (U : Q) (j : Bool) : (step U j).IsHermitian := by
  simp [step,turn,Matrix.IsHermitian,(tests_sharp.hermitian j).eq,Matrix.mul_assoc]


theorem effect_bound {F L : Q} (hf : IsBinaryEffect F)
    (hl : L.IsHermitian) (hz : L.trace = 0) (r : ℝ) :
    4*r*(F * L).trace.re ≤ energy L + 2*r^2 := by
  have hn := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hf.1 hf.2)).1
  rw [Matrix.mul_sub, Matrix.mul_one,trace_sub,Complex.sub_re] at hn
  have hg := energy_nonneg (L - r • (F+F-1))
  have ht : (1 : Q).trace.re = 2 := by simp
  simp only [energy,conjTranspose_sub,conjTranspose_add,conjTranspose_smul,star_trivial,
    conjTranspose_one,hf.1.isHermitian.eq,hl.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    trace_sub,trace_add,trace_smul,trace_mul_comm L F,Complex.smul_re,smul_eq_mul,
    Complex.sub_re,Complex.add_re,ht,hz,Complex.zero_re] at hg
  rw [energy,hl.eq]
  linarith only [hg,mul_nonneg (sq_nonneg r) hn]

def gain (F G U : Q) :=
  (F * step U false).trace.re + (G * step U true).trace.re

theorem gain_le {U F G : Q} (hu : Uᴴ * U = 1) (hf : IsBinaryEffect F)
    (hg : IsBinaryEffect G) : gain F G U ≤ 2 := by
  have h (E : Q) (he : IsBinaryEffect E) (j : Bool) :=
    effect_bound he (step_hermitian U j) (step_zero hu j) 1
  simp_rw [energy_step hu] at h
  unfold gain
  linarith only [h F hf false,h G hg true]

theorem gain_lo {U F G : Q} (hu : Uᴴ * U = 1) (hf : IsBinaryEffect F)
    (hg : IsBinaryEffect G) : -2 ≤ gain F G U := by
  have h := gain_le hu (F := 1-F) (G := 1-G)
    ⟨hf.2,by simpa using hf.1⟩ ⟨hg.2,by simpa using hg.1⟩
  simp only [gain,Matrix.sub_mul,Matrix.one_mul,trace_sub,step_zero hu,Complex.sub_re,
    Complex.zero_re] at h ⊢
  linarith


theorem gain_two {U V F G : Q} (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hz : (Uᴴ * V).trace = 0) (hf : IsBinaryEffect F) (hg : IsBinaryEffect G) :
    gain F G U + gain F G V ≤ 4*cosine := by
  have h (E : Q) (he : IsBinaryEffect E) (j : Bool) :=
    effect_bound he ((step_hermitian U j).add (step_hermitian V j))
      (by rw [trace_add,step_zero hu,step_zero hv,add_zero]) (2*cosine)
  simp only [Matrix.mul_add,trace_add,Complex.add_re] at h
  apply le_of_mul_le_mul_left _ cosine_pos
  unfold gain
  linarith only [h F hf false,h G hg true,cosine_sq,pair_step hu hv hz]

theorem gain_sum {U : Fin 4 → Q} (h : Quartet U) (F G : Q) :
    ∑ i, gain F G (U i) = 0 := by
  simp only [gain,step,Finset.sum_add_distrib,← Complex.re_sum,← trace_sum,
    ← Matrix.mul_sum,twirl h,tests_zero]
  simp

structure Sorted (p : Fin 4 → ℝ) : Prop where
  h₀ : p 1 ≤ p 0
  h₁ : p 2 ≤ p 1
  h₂ : p 3 ≤ p 2
  last : 0 ≤ p 3

theorem Sorted.bounds {p : Fin 4 → ℝ} (h : Sorted p) (i : Fin 4) :
    0 ≤ p i ∧ p i ≤ p 0 := by
  fin_cases i <;> constructor <;> linarith! only [h.h₀,h.h₁,h.h₂,h.last]

def strength (p : Fin 4 → ℝ) :=
  p 0 - p 1 + 2*cosine*(p 1 - p 2) + (p 2 - p 3)

/-- The three differences of consecutive weights control both tests together. -/
theorem weighted_gain {U : Fin 4 → Q} (h : Quartet U) {p : Fin 4 → ℝ}
    (hp : Sorted p) {F G : Q} (hf : IsBinaryEffect F) (hg : IsBinaryEffect G) :
    ∑ i, p i * gain F G (U i) ≤ 2 * strength p := by
  have hz := gain_sum h F G
  rw [Fin.sum_univ_four] at hz ⊢
  unfold strength
  have hb := gain_two (h.unitary 0) (h.unitary 1) (h.orthogonal 0 1 (by decide)) hf hg
  linarith only [congrArg (fun x => p 2 * x) hz,
    mul_le_mul_of_nonneg_left (gain_le (h.unitary 0) hf hg) (sub_nonneg.mpr hp.h₀),
    mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp.h₁),
    mul_le_mul_of_nonneg_left (gain_lo (h.unitary 3) hf hg) (sub_nonneg.mpr hp.h₂)]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged
