import RecognitionPhysics.Derivation.Quantum.QubitPolygon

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

/-- A single rotated basis works for all three segments. -/
def frame : Fin 4 → Q := ![1,bisector,axis * bisector,axis]

theorem frame_axis_star : axisᴴ = axis := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [axis]

theorem frame_axis_sq : axis * axis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [axis,Matrix.mul_apply,Fin.sum_univ_two]

theorem frame_ok : Quartet frame := by
  have ha : axis.trace = 0 := by simp [axis,trace,Fin.sum_univ_two]
  have hb : bisector.trace = 0 := by
    norm_num [bisector,qubitZ,qubitX,trace,Fin.sum_univ_two]
  have hab : (axis * bisector).trace = 0 := by
    norm_num [axis,bisector,qubitZ,qubitX,trace,Fin.sum_univ_two,Matrix.mul_apply]
  have hba : (bisector * axis).trace = 0 := (trace_mul_comm _ _).trans hab
  have hab' : (bisector * axis * bisector).trace = 0 := by
    rw [trace_mul_cycle,bisector_square,Matrix.one_mul,ha]
  have ha' : axis * (axis * bisector) = bisector := by
    rw [← Matrix.mul_assoc,frame_axis_sq,Matrix.one_mul]
  have hb' : bisector * axis * axis = bisector := by
    rw [Matrix.mul_assoc,frame_axis_sq,Matrix.mul_one]
  have hc : bisector * axis * (axis * bisector) = 1 := by
    rw [Matrix.mul_assoc,ha',bisector_square]
  constructor
  · intro i
    fin_cases i <;> simp [frame,bisector_hermitian.eq,bisector_square,frame_axis_star,frame_axis_sq,hc]
  · have habb : (bisector * (axis * bisector)).trace = 0 := by rw [← Matrix.mul_assoc,hab']
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
      simp [frame,bisector_hermitian.eq,frame_axis_star,ha,hb,habb,hab,hba,hab',ha',hb']


theorem axis_reverses (j : Bool) : step axis j = -qubitTests j := by
  have h : axis * qubitTests j = -(qubitTests j * axis) := by
    cases j <;> ext i k <;> fin_cases i <;> fin_cases k <;>
      norm_num [qubitTests,qubitZ,qubitX,axis,Matrix.mul_apply,Fin.sum_univ_two]
  rw [step,turn,frame_axis_star,h,Matrix.neg_mul,Matrix.mul_assoc,frame_axis_sq,Matrix.mul_one]

theorem readout_trace (j : Bool) : (readout j * qubitTests j).trace = 1 := by
  have hr : readout j * qubitTests j = readout j := by
    unfold readout positiveProjection
    rw [Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,tests_sharp.involution j,add_comm]
  rw [hr,(readout_density j).2]

theorem bisector_trace (j : Bool) : (plus * step bisector j).trace = (cosine : ℂ) := by
  have h : bisector * plus = plus := by
    rw [plus,positiveProjection,Matrix.mul_smul, Matrix.mul_add,Matrix.mul_one,bisector_square,
      add_comm]
  rw [step,turn,bisector_hermitian.eq,trace_mul_cycle',← Matrix.mul_assoc,h,
    ← Matrix.mul_assoc]
  have hp : plus * bisector = plus := by
    rw [plus,positiveProjection,Matrix.smul_mul,Matrix.add_mul,Matrix.one_mul,bisector_square,
      add_comm]
  rw [hp,test_trace]

def Mass.weights (w : Mass) (f i : Fin 4) : ℝ :=
  if f = 0 then (if i = 0 then w.a else 0) else
  if f = 1 then (if i = 0 ∨ i = 1 then w.b/2 else 0) else
  if f = 2 then (if i = 3 then 0 else w.c/3) else w.d/4

def Mass.model (w : Mass) : Mixture (Fin 4) where
  U := fun _ => frame
  unit := fun _ => frame_ok
  p := w.weights
  sorted := by
    intro f
    fin_cases f <;> constructor <;> simp +decide [weights] <;> linarith only [w.ha,w.hb,w.hc,w.hd]
  total := by
    simp +decide [Fin.sum_univ_four,weights]
    linarith only [w.total]

theorem Mass.model_q (w : Mass) : w.model.capacity = w.q := by
  simp +decide [Mixture.capacity,model,weights,strength,q,Fin.sum_univ_four]
  ring

theorem Mass.model_error (w : Mass) : 1 - w.model.rate = w.error := by
  simp +decide [Mixture.rate,model,weights,error,Fin.sum_univ_four]
  linarith only [w.total]


def read (j : Bool) (f : Fin 4) : Q := if f = 1 then plus else readout j

def witness (j : Bool) := lift (read j)

theorem witness_effect (j : Bool) : IsBinaryEffect (witness j) := by
  apply lift_effect
  intro f
  by_cases he : f = 1
  · simpa [read,he] using report_effect (η := 1) (by norm_num) le_rfl
  · simp only [read,if_neg he]
    exact readout_effect j

theorem Mass.witness_signal (w : Mass) (j : Bool) :
    w.model.signal (witness j) j = w.q := by
  have h := twirl frame_ok (qubitTests j)
  rw [tests_zero,mul_zero,zero_smul] at h
  have ht : ∑ i, (readout j * step (frame i) j).trace.re = 0 := by
    rw [← Complex.re_sum,← trace_sum,← Matrix.mul_sum]
    unfold step
    rw [h,Matrix.mul_zero,trace_zero,Complex.zero_re]
  have hb : step 1 j = qubitTests j := by simp [step,turn]
  have hh : (readout j * step axis j).trace.re = -1 := by
    simp [axis_reverses,readout_trace]

  simp +decide [Fin.sum_univ_four,frame,Matrix.cons_val_two,Matrix.cons_val_three,vecHead,vecTail,hb,hh,readout_trace] at ht
  rw [Mixture.signal_eq]
  simp only [witness,block_lift,model]
  simp +decide [read,weights,Fin.sum_univ_four,frame,Matrix.cons_val_two,Matrix.cons_val_three,vecHead,vecTail,hb,hh,readout_trace,
    bisector_trace,test_trace,q]
  linarith only [congrArg (fun x => w.c*x) ht,congrArg (fun x => w.d*x) ht]

theorem Mass.realizes (w : Mass) : Attains w.model witness := by
  refine ⟨witness_effect,?_⟩
  rw [w.witness_signal,w.witness_signal,w.model_q,two_mul]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Flagged
