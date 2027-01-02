import RecognitionPhysics.Derivation.Quantum.QubitJoint

/-!
# Completing the square in the eigenvalue difference

Here η is the absolute signal divided by the bisector cosine,
u is four times the limiting fidelity minus one, and d is the
difference between the eigenvalues of the limiting state.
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


theorem polynomial {u d η : ℝ} (hu : η/2 ≤ u) (hu' : u ≥ 2*d+d^2)
    (hd : 0 ≤ d) (hp : 0 ≤ η) (hs : η ≤ 1/2)
    (h : η^2*(1-d^2)^2 - 4*d*η*(1-d)^2 ≤ 2*((u-d^2)^2-4*d^2)) :
    η/2 + 5*η^2/16 - 7*η^3/10 ≤ u := by
  by_contra! hh
  have hn : 0 < η := by
    by_contra! hn
    have he := le_antisymm hn hp
    subst η
    norm_num at hh hu
    linarith
  have hc : d ≤ η/3 := by
    nlinarith only [hh,hu',sq_nonneg d,pow_nonneg hp 3,mul_le_mul_of_nonneg_left hs hp,hp]
  have h4 : 0 ≤ η^4 := pow_nonneg hp _
  have hsq := pow_le_pow_left₀ (show 0 ≤ d*(η+d) by positivity)
    (mul_le_mul hc (add_le_add le_rfl hc) (by positivity) (by positivity)) 2
  have hlo : η^2/2 + 5*η^3/8 - 6*η^4/5 ≤ 2*u^2 := by
    linarith only [h,h4,hsq,sq_nonneg (d - η/4 + 5*η^2/16),mul_nonneg hp (sq_nonneg (d-η/4)),
      mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hu),mul_nonneg (pow_nonneg hd 4) (sq_nonneg η)]
  have hg := mul_lt_mul_of_pos_right hh hn
  have hj : 0 ≤ (η/2+5*η^2/16-u)*(u+η/2+5*η^2/16-η) := by
    apply mul_nonneg <;> linarith only [hu,hh,sq_nonneg η,pow_nonneg hp 3]
  linarith only [hg,hj,hlo,h4]

open WeakSignal

theorem quadratic_cost [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ} {η : ℝ}
    (hp : 0 ≤ η) (hs : η ≤ 1/2) (ha : admissible (η*cosine) K) :
    cost K ≤ 3/4-η/8-5*η^2/64+7*η^3/40 := by
  obtain ⟨t,ht,hf,h⟩ := constraint hp ha
  have hm : cost K ∈ costs |1-(1-η*cosine)| := by
    rw [sub_sub_cancel,abs_of_nonneg (mul_nonneg hp cosine_pos.le)]
    exact ⟨A,O,_,_,_,_,K,ha,rfl⟩
  have hu : cost K ≤ tangent (η*cosine) := by
    have hh := (budget_costs _ _).mp (@uniform (1-η*cosine)) hm
    rwa [sub_sub_cancel,abs_of_nonneg (mul_nonneg hp cosine_pos.le)] at hh
  rw [tangent,mul_left_comm,cosine_sq] at hu
  have hc := polynomial (u := 4*(1-cost K)-1) (d := 2*t-1) (by linarith) (by nlinarith)
    (by linarith) hp hs (by linarith only [h])
  linarith only [hc]

theorem quadratic_binary {η : ℝ} (hp : 0 ≤ η) (hs : η ≤ 1/2) :
    3/4-η/8-5*η^2/64-η^3/8 ≤ binaryCurve η := by
  let r := Real.sqrt (1-η)
  have hr : r^2 = 1-η := Real.sq_sqrt (by linarith)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : 7/10 ≤ r := by nlinarith
  have hr₂ : r ≤ 1 := by nlinarith
  have h5 : (17/10:ℝ)^5 ≤ (1+r)^5 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hg : 0 ≤ (1-r)^3*((1+r)^5/8-7/4+7*(1-r)/4-5*(1-r)^2/8+5*(1-r)^3/64) := by
    apply mul_nonneg (pow_nonneg (sub_nonneg.mpr hr₂) _)
    linarith only [h5,hr₂,mul_nonneg hr₀ (sub_nonneg.mpr hr₂),
      pow_nonneg (sub_nonneg.mpr hr₂) 3]
  have hk : ¬ 1-η ≤ η^2 := by nlinarith
  rw [binaryCurve,if_neg hk]
  change _ ≤ 1 - 1/(1+r)^2
  rw [show η = 1-r^2 by linarith]
  field_simp
  linarith only [hg]

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature
