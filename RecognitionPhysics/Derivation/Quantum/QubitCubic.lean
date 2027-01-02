import RecognitionPhysics.Derivation.Quantum.QubitFrontier

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping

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

variable {q t : ℝ}

/-- The reverse channel uses the root t of this equation on the unit interval. -/
structure Cubic (q t : ℝ) : Prop where
  lower : 0 ≤ q
  upper : q ≤ 1
  pos : 0 < t
  limit : t ≤ 1
  cube : q * t^3 = 2*t^2 - 1

theorem root (hq : 0 ≤ q) (hu : q ≤ 1) : ∃ t, Cubic q t := by
  let f : ℝ → ℝ := fun x => 2*x^2 - 1 - q*x^3
  have hf : Continuous f := by unfold f; fun_prop
  have hv : 0 ∈ Set.Icc (f 0) (f 1) := by
    constructor <;> unfold f <;> linarith
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hv
  unfold f at he
  refine ⟨t,hq,hu,lt_of_le_of_ne ht.1 ?_,ht.2,by linarith⟩
  intro hz
  rw [← hz] at he
  norm_num at he

def weight (t : ℝ) := 1 - t^2

def error (t : ℝ) := weight t * (1 + weight t)

theorem Cubic.weight_nonneg (h : Cubic q t) : 0 ≤ weight t := by
  unfold weight
  nlinarith [h.pos,h.limit]

theorem Cubic.weight_le (h : Cubic q t) : weight t ≤ 1/2 := by
  unfold weight
  have he := h.cube
  have hl := h.lower
  have ht := h.pos
  linarith [show 0 ≤ q*t^3 by positivity]

theorem Cubic.first (h : Cubic q t) :
    (1 - q*q) * (t^2)^2 = (weight t)^2 + weight t*q*t := by
  unfold weight
  linear_combination (-q*t-1)*h.cube

theorem Cubic.total (h : Cubic q t) :
    (1 - q*q) * (t^2)^2 + ((q*t^2)^2 + weight t*q*t*t^2) = 1 - error t := by
  unfold error weight
  linear_combination (1-t^2)*h.cube

theorem Cubic.gain (h : Cubic q t) :
    (error t * (2-q*q) - (1-q*q)) * t^6 =
      (weight t)^3 * (1 - 2*(weight t)^2) := by
  unfold error weight
  linear_combination (1-(1-t^2)*(1+(1-t^2))) * (q*t^3 + (2*t^2-1)) * h.cube

/-- A strict improvement over the two uncorrelated inputs. -/
theorem Cubic.strict (h : Cubic q t) (hu : q < 1) :
    (1-q*q)/(2-q*q) < error t := by
  have ht := h.pos
  have hs : t < 1 := h.limit.lt_of_ne (by
    intro he
    have ha := h.cube
    rw [he] at ha
    linarith)
  have hw : 0 < weight t := by unfold weight; nlinarith
  have hx : 0 < 1-2*(weight t)^2 := by nlinarith [h.weight_le]
  have hv : 0 < 2-q*q := by nlinarith [h.lower]
  apply (div_lt_iff₀ hv).mpr
  apply sub_pos.mp
  apply pos_of_mul_pos_left _ (pow_nonneg ht.le 6)
  rw [h.gain]
  positivity

theorem Cubic.unique {s : ℝ} (h : Cubic q t) (k : Cubic q s) : t = s := by
  have ht := h.pos
  have hs := k.pos
  have hz : q*(t^2+t*s+s^2) - 2*(t+s) < 0 := by
    have hb : t^2+t*s+s^2 ≤ 2*(t+s) - t := by
      nlinarith [h.limit,k.limit]
    nlinarith [h.upper,show 0 ≤ t^2+t*s+s^2 by positivity]
  have he : (t-s)*(q*(t^2+t*s+s^2) - 2*(t+s)) = 0 := by
    linear_combination h.cube - k.cube
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hz.ne)

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Damping
