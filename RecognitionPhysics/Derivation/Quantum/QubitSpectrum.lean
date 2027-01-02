import RecognitionPhysics.Derivation.Quantum.QubitSlack

/-!
# The eigenvalue gap of the limiting state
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


theorem trace_pos {X Y : Q} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  obtain ⟨D,rfl⟩ : ∃ D : Q, Y = Dᴴ * D := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  rw [←Matrix.mul_assoc,trace_mul_comm,←Matrix.mul_assoc]
  exact (Complex.nonneg_iff.mp (hx.mul_mul_conjTranspose_same _).trace_nonneg).1

theorem line_det (T : Q) (t : ℝ) :
    (line t - T).det = (t:ℂ)^2 - t * T.trace + T.det := by
  simp [line,det_fin_two,trace_fin_two]
  ring

theorem state_square {T : Q} (h : IsDensity T) : T*T = T - T.det • (1:Q) := by
  have he : T 1 1 = 1 - T 0 0 := by
    rw [eq_sub_iff_add_eq,add_comm]
    simpa only [trace_fin_two] using h.2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,det_fin_two,Fin.sum_univ_two,he] <;> ring

structure SpectrumData (T : Q) (f t : ℝ) : Prop where
  density : IsDensity T
  upper : (line t - T).PosSemidef
  half : 1/2 ≤ t
  unit : t ≤ 1
  square : t^2 ≤ f
  det : T.det = (t:ℂ)*(1-t)

theorem spectrum_data {K : A → Matrix O (Fin 2) ℂ} {T : Q} {f : ℝ}
    (hk : KrausTracePreserving K) (ht : IsDensity T) (hl : Limited K T f) :
    ∃ t, SpectrumData T f t := by
  obtain ⟨t,E,he,hp,hm⟩ := top_state ht.1
  have hhalf : 1/2 ≤ t := by
    have h := (Complex.nonneg_iff.mp hp.trace_nonneg).1
    rw [trace_sub,ht.2,line,trace_smul] at h
    norm_num [trace_fin_two] at h
    linarith
  have hd : T.det = (t:ℂ)*(1-t) := by
    have hz : (line t - T).det = 0 := by
      by_contra hn
      have h := nonsing_inv_mul_cancel_left (line t - T) E (isUnit_iff_ne_zero.mpr hn)
      rw [Matrix.sub_mul,line,Matrix.smul_mul,Matrix.one_mul,hm,sub_self,Matrix.mul_zero] at h
      have hz := he.2
      rw [←h,trace_zero] at hz
      exact zero_ne_one hz
    rw [line_det,ht.2] at hz
    linear_combination hz
  have hu : t ≤ 1 := by
    have hn := (Complex.nonneg_iff.mp ht.1.det_nonneg).1
    rw [hd] at hn
    simp only [Complex.mul_re,Complex.sub_re,Complex.one_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero] at hn
    nlinarith
  refine ⟨t,ht,hp,hhalf,hu,?_,hd⟩
  have hz : IsBinaryEffect (0 : Matrix O O ℂ) := ⟨.zero,by rw [sub_zero]; exact .one⟩
  obtain ⟨_,_,_,hx,hy,_,hs⟩ := slack hk ht hl hz
  have hp' := hx.add hy
  rw [hs] at hp'
  have h := trace_pos hp' he.1
  rw [Matrix.sub_mul,line,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_assoc,hm,Matrix.mul_smul,
    hm,trace_sub,trace_smul,trace_smul,trace_smul,he.2] at h
  simp only [smul_eq_mul,mul_one,←Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re] at h
  nlinarith

theorem slack_det {T : Q} {f t : ℝ} (h : SpectrumData T f t) :
    (line f - T*T).det = ((f - t^2) * (f - (1-t)^2) : ℝ) := by
  rw [state_square h.density,h.det,sub_sub_eq_add_sub]
  have he : line f + ((t:ℂ)*(1-t)) • (1:Q) = line (f+t*(1-t)) := by
    simp only [line,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
      add_smul]
  rw [he,line_det,h.density.2,h.det]
  push_cast
  ring

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature
