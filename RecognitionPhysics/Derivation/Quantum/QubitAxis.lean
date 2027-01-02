import RecognitionPhysics.Derivation.Quantum.QubitTilt

/-!
# A score bound for either orientation of a qubit test
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]


theorem transport {e a c b : ℝ} (ha : 0 ≤ a) (he : a ≤ e)
    (hb : 0 ≤ b) (h : e * (e-c) ≤ b) : a * (a-c) ≤ b := by
  by_cases h' : a ≤ c
  · exact (mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr h')).trans hb
  exact (mul_le_mul he (sub_le_sub he le_rfl) (by linarith) (ha.trans he)).trans h

theorem axis_bound {K : A → Matrix O (Fin 2) ℂ} {T P : Q} {f k t ν : ℝ}
    {F : Matrix O O ℂ} (hk : KrausTracePreserving K)
    (h : SpectrumData T f t) (hl : Limited K T f)
    (hf : IsBinaryEffect F) (p : Axis T P t k) (hn : 0 ≤ ν)
    (hv : (P * pull K F).trace.re = ν) :
    t^2*(1-t)^2 * ν^2 - (2*t-1)*(1-t)^2 * k * ν ≤ (f-t^2)*(f-(1-t)^2) := by
  obtain ⟨a,X,Y,hx,hy,hx',hs⟩ := slack hk h.density hl hf
  have hi := tilt_pair h p hx hy hs
  have hs0 := sub_nonneg.mpr h.unit
  have he : t^2*(1-t) * ν ≤ -(tilt T P t k * X).trace.re := by
    rw [hx',Matrix.mul_sub,line,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,
      tilt_trace h p,smul_zero,zero_sub,Complex.neg_re,neg_neg,
      ← Matrix.mul_assoc,trace_mul_comm _ T,← Matrix.mul_assoc,← Matrix.mul_assoc,
      tilt_compress h p,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
      trace_add,trace_smul,trace_smul]
    simp only [smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,hv]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg p.nonneg hs0)
      (trace_pos h.upper (pull_pos K hf.1)))
  have hf' : 0 ≤ (f-t^2)*(f-(1-t)^2) :=
    mul_nonneg (sub_nonneg.mpr h.square) (by nlinarith [h.half,h.square])
  have hj := transport (mul_nonneg (mul_nonneg (sq_nonneg _) hs0) hn) he
    (mul_nonneg (sq_nonneg t) hf') hi
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by nlinarith [h.half])
  nlinarith only [hj]

theorem signed_score {K : A → Matrix O (Fin 2) ℂ} {T P : Q} {f k t ν : ℝ}
    {F : Matrix O O ℂ} (hk : KrausTracePreserving K)
    (h : SpectrumData T f t) (hl : Limited K T f)
    (hf : IsBinaryEffect F) (hp : P.IsHermitian) (hz : P.trace = 0) (hd : P.det = -1)
    (hp' : |(P*T).trace.re| = k*(2*t-1)) (hk' : 0 ≤ k) (hu : k^2 ≤ 1)
    (hn : 0 ≤ ν) (hv : (P * pull K F).trace.re = ν) :
    t^2*(1-t)^2 * ν^2 - (2*t-1)*(1-t)^2 * k * ν ≤ (f-t^2)*(f-(1-t)^2) := by
  have hi := trace_real hp h.density.1.isHermitian
  rcases le_total 0 (P*T).trace.re with h0|h0
  · rw [abs_of_nonneg h0] at hp'
    exact axis_bound hk h hl hf ⟨hp,hz,hd,Complex.ext hp' hi,hk',hu⟩ hn hv
  rw [abs_of_nonpos h0] at hp'
  have he : IsBinaryEffect (1-F) := ⟨hf.2,by rw [sub_sub_cancel]; exact hf.1⟩
  have ha : Axis T (-P) t k := by
    refine ⟨hp.neg,by rw [trace_neg,hz,neg_zero],?_,?_,hk',hu⟩
    · simp [det_neg,hd]
    rw [Matrix.neg_mul,trace_neg]
    exact Complex.ext hp' (by simp [hi])
  apply axis_bound hk h hl he ha hn
  rw [pull_sub hk,Matrix.neg_mul,Matrix.mul_sub,Matrix.mul_one,trace_neg,trace_sub,hz,
    zero_sub,neg_neg,hv]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature
