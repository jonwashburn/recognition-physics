import RecognitionPhysics.Derivation.Quantum.QubitMixed

/-!
# A tilted observable for a signed qubit test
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


structure Axis (T P : Q) (t k : ℝ) : Prop where
  hermitian : P.IsHermitian
  trace : P.trace = 0
  det : P.det = -1
  proj : (P*T).trace = ((k*(2*t-1):ℝ):ℂ)
  nonneg : 0 ≤ k
  unit : k^2 ≤ 1

def tilt (T P : Q) (t k : ℝ) : Q :=
  (t:ℂ) • P - (2*(k:ℂ)) • T + (k:ℂ) • (1:Q)

variable {T P : Q} {f t k : ℝ}

theorem tilt_hermitian (h : SpectrumData T f t) (p : Axis T P t k) :
    (tilt T P t k).IsHermitian := by
  rw [IsHermitian]
  simp [tilt,p.hermitian.eq,h.density.1.isHermitian.eq]

theorem tilt_trace (h : SpectrumData T f t) (p : Axis T P t k) :
    (tilt T P t k).trace = 0 := by
  rw [tilt,trace_add,trace_sub,trace_smul,trace_smul,trace_smul,p.trace,h.density.2]
  norm_num [trace_fin_two]
  ring

theorem tilt_det (h : SpectrumData T f t) (p : Axis T P t k) :
    (tilt T P t k).det = -((t^2-k^2*(2*t-1):ℝ):ℂ) := by
  rw [tilt,combination,p.det,h.det,p.trace,h.density.2,p.proj]
  push_cast
  ring

theorem tilt_scalar (h : SpectrumData T f t) (p : Axis T P t k) :
    (tilt T P t k*T).trace = ((k*(1-t)*(2*t-1):ℝ):ℂ) := by
  rw [tilt,Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,trace_add,trace_sub,trace_smul,trace_smul,trace_smul,
    state_square h.density,trace_sub,trace_smul,h.density.2,h.det,p.proj]
  simp only [smul_eq_mul,trace_fin_two]
  norm_num
  ring

theorem tilt_compress (h : SpectrumData T f t) (p : Axis T P t k) :
    T * tilt T P t k * T = ((t^2*(1-t):ℝ):ℂ) • P +
      ((k*(1-t):ℝ):ℂ) • (line t-T) := by
  rw [compress,tilt_trace h p,tilt_scalar h p,h.det,tilt,line]
  push_cast
  module

theorem tilt_pair (h : SpectrumData T f t) (p : Axis T P t k) {X Y : Q}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) (he : X+Y = line f-T*T) :
    let e := -(tilt T P t k * X).trace.re
    e * (e - k*(1-t)*(2*t-1)) ≤ t^2 * ((f-t^2)*(f-(1-t)^2)) := by
  have hn : 0 ≤ 2*t-1 := by linarith [h.half]
  have hb : 0 ≤ t^2-k^2*(2*t-1) := by
    nlinarith only [sq_nonneg (1-t),mul_le_mul_of_nonneg_right p.unit hn]
  have hu : t^2-k^2*(2*t-1) ≤ t^2 := sub_le_self _ (mul_nonneg (sq_nonneg k) hn)
  have hi := negative_product (tilt_hermitian h p) (tilt_trace h p) (tilt_det h p) hb hu hx hy
  rw [he,slack_det h,Complex.ofReal_re] at hi
  have hs := congrArg (fun M => (tilt T P t k * M).trace.re) he
  dsimp only at hs
  rw [Matrix.mul_add,Matrix.mul_sub,line,Matrix.mul_smul,Matrix.mul_one,
    state_square h.density,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    trace_add,trace_sub,trace_sub,trace_smul,trace_smul,tilt_trace h p,tilt_scalar h p] at hs
  simp only [smul_zero,zero_sub,sub_zero,Complex.add_re,Complex.neg_re,Complex.ofReal_re] at hs
  have hY : (tilt T P t k * Y).trace.re = -(tilt T P t k * X).trace.re - k*(1-t)*(2*t-1) := by
    linarith only [hs]
  rw [hY] at hi
  exact hi

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature
