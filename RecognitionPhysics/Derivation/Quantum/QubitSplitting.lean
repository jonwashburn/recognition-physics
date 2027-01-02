import RecognitionPhysics.Derivation.Quantum.QubitFrame

/-!
# The two-test signal survives a splitting into qubit outputs

The signal is additive on subchannels. A pair of optimum projective
readouts can be passed through a common trace-preserving map with a
finite classical label and a qubit in each branch.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection Minimax Curvature
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

theorem reflect_bound {H F : Matrix O O ℂ} (h : H.IsHermitian) (hf : IsBinaryEffect F) :
    ∃ U : Matrix O O ℂ, U.IsHermitian ∧ U*U = 1 ∧
      (F * H).trace.re ≤ (positiveProjection U * H).trace.re := by
  let V : Matrix O O ℂ := h.eigenvectorUnitary
  let d : O → ℂ := fun i => h.eigenvalues i
  let s : O → ℂ := fun i => if 0 ≤ h.eigenvalues i then 1 else -1
  have hd : H = V * Matrix.diagonal d * Vᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hv' : V * Vᴴ = 1 := h.eigenvectorUnitary.property.2
  let U := V * Matrix.diagonal s * Vᴴ
  have hs : (Matrix.diagonal s)ᴴ = Matrix.diagonal s := by
    ext i j
    by_cases hij : i=j
    · subst j
      by_cases h0 : 0 ≤ h.eigenvalues i <;> simp [s,h0]
    · simp [hij, Ne.symm hij]
  have hs' : Matrix.diagonal s * Matrix.diagonal s = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    by_cases h0 : 0 ≤ h.eigenvalues i <;> simp [s,h0]
  refine ⟨U,?_,?_,?_⟩
  · change Uᴴ = _
    simp only [U,conjTranspose_mul,conjTranspose_conjTranspose,hs,Matrix.mul_assoc]
  · rw [show U = V * Matrix.diagonal s * Vᴴ from rfl]
    rw [Matrix.mul_assoc,←Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul,
      ← Matrix.mul_assoc, Matrix.mul_assoc V,hs',Matrix.mul_one,hv']

  · have ht (B : Matrix O O ℂ) : (B * H).trace.re =
        ∑ i, ((Vᴴ * B * V) i i).re * h.eigenvalues i := by
      conv_lhs => rw [hd,← Matrix.mul_assoc,trace_mul_comm]
      simp only [←Matrix.mul_assoc,Matrix.trace,Matrix.diag_apply,mul_diagonal,
        Complex.re_sum,d,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have he : Vᴴ * U * V = Matrix.diagonal s := by
      simp only [U, ← Matrix.mul_assoc,hv,Matrix.one_mul]
      rw [Matrix.mul_assoc,hv,Matrix.mul_one]
    rw [ht,ht]
    apply Finset.sum_le_sum
    intro i _
    have hh : 0 ≤ (Vᴴ * F * V) i i :=
      (hf.1.conjTranspose_mul_mul_same V).diag_nonneg
    have hi : 0 ≤ (Vᴴ * (1-F) * V) i i :=
      (hf.2.conjTranspose_mul_mul_same V).diag_nonneg
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,hv] at hi
    have hu : ((Vᴴ * F * V) i i).re ≤ 1 := by
      simpa using (Complex.nonneg_iff.mp hi).1
    simp only [positiveProjection,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_add,
      Matrix.mul_one,Matrix.add_mul,he,hv,Matrix.smul_apply,Matrix.add_apply,
      Matrix.one_apply_eq,diagonal_apply_eq,smul_eq_mul,s]
    split
    · rename_i hpos
      norm_num
      exact mul_le_of_le_one_left hpos hu
    · rename_i hneg
      norm_num
      exact mul_nonpos_of_nonneg_of_nonpos (Complex.nonneg_iff.mp hh).1 (le_of_not_ge hneg)

def score (K : A → Matrix O (Fin 2) ℂ) (F : Bool → Matrix O O ℂ) : ℝ :=
  ((F true * krausReport K (qubitTests true)).trace.re +
    (F false * krausReport K (qubitTests false)).trace.re)/2

theorem score_eq [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ}
    (hk : KrausTracePreserving K) (F : Bool → Matrix O O ℂ) :
    score K F = signal K F := by
  have h (j : Bool) : (F j * krausReport K (qubitTests j)).trace.re =
       2 * guessingSuccess K (readout j) (other j) (F j) - 1 := by
    simpa [WeakSignal.shift] using WeakSignal.score_trace hk (F j) 0 j
  unfold score signal
  rw [h,h]
  ring

theorem sharp_score (K : A → Matrix O (Fin 2) ℂ)
    {F : Bool → Matrix O O ℂ} (hF : ∀ i, IsBinaryEffect (F i)) :
    ∃ U : Bool → Matrix O O ℂ, (∀ i, (U i).IsHermitian) ∧ (∀ i, U i * U i = 1) ∧
      score K F ≤ score K (fun i => positiveProjection (U i)) := by
  have h (i : Bool) : (krausReport K (qubitTests i)).IsHermitian := by
    change (krausReport K (qubitTests i))ᴴ = _
    simp only [krausReport,conjTranspose_sum,conjTranspose_mul,
      conjTranspose_conjTranspose,(qubitTests_hermitian i).eq,Matrix.mul_assoc]
  choose U hu hs hx using fun i => reflect_bound (h i) (hF i)
  exact ⟨U,hu,hs,div_le_div_of_nonneg_right (add_le_add (hx true) (hx false)) (by norm_num)⟩

omit [DecidableEq O] in
theorem output_nonempty {K : A → Matrix O (Fin 2) ℂ} (hk : KrausTracePreserving K) :
    Nonempty O := by
  by_contra! hn
  have hh := congrArg (fun X : Q => X 0 0) hk
  simp [Matrix.sum_apply,Matrix.mul_apply] at hh

theorem transport_score {J : Type} [Fintype J] (K : A → Matrix O (Fin 2) ℂ)
    {D : J → Matrix (Fin 2) O ℂ} (hd : KrausTracePreserving D)
    {F : Bool → Matrix O O ℂ} {G : J → Bool → Q}
    (he : ∀ j i, D j * F i = G j i * D j) :
    score K F = ∑ j, score (fun a => D j * K a) (G j) := by
  have hx (i : Bool) : (F i * krausReport K (qubitTests i)).trace =
      ∑ j, (G j i * krausReport (fun a => D j * K a) (qubitTests i)).trace := by
    have hh (j : J) : G j i * krausReport (fun a => D j * K a) (qubitTests i) =
        D j * (F i * krausReport K (qubitTests i)) * (D j)ᴴ := by
      rw [←Matrix.mul_assoc,he]
      simp only [krausReport,conjTranspose_mul,Matrix.sum_mul,Matrix.mul_sum,Matrix.mul_assoc]
    have hr j : (G j i * krausReport (fun a => D j * K a) (qubitTests i)).trace =
        ((D j)ᴴ * D j * (F i * krausReport K (qubitTests i))).trace := by
      rw [hh,trace_mul_comm,← Matrix.mul_assoc]
    simp_rw [hr]
    rw [← trace_sum,← Matrix.sum_mul,show (∑ j, (D j)ᴴ * D j) = 1 from hd,Matrix.one_mul]
  simp only [score,hx,Complex.re_sum,← Finset.sum_div,Finset.sum_add_distrib]

theorem split_channel [DecidableEq A] {q : ℝ} {K : A → Matrix O (Fin 2) ℂ}
    (hk : admissible q K) :
    ∃ (J : Type) (_ : Fintype J) (D : J → Matrix (Fin 2) O ℂ) (G : J → Bool → Q),
      KrausTracePreserving D ∧ (∀ j i, IsBinaryEffect (G j i)) ∧
        q ≤ ∑ j, score (fun a => D j * K a) (G j) := by
  obtain ⟨ht,F,hF,hq⟩ := hk
  haveI := output_nonempty ht
  obtain ⟨U,hu,hs,hx⟩ := sharp_score K hF
  obtain ⟨J,f,D,G,hd,hg,he⟩ := pair_frame hu hs
  rw [score_eq ht,transport_score K hd he] at hx
  exact ⟨J,f,D,G,hd,hg,hq.trans hx⟩

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
