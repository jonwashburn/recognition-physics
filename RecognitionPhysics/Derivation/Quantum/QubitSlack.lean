import RecognitionPhysics.Derivation.Quantum.QubitBranches

/-!
# Spectral slack in the two branches of a qubit decision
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


def line (x : ℝ) : Q := (x:ℂ) • (1:Q)

theorem line_pos {x : ℝ} (hx : 0 ≤ x) : (line x).PosSemidef :=
  Matrix.PosSemidef.one.smul (show (0:ℂ) ≤ x from Complex.nonneg_iff.mpr ⟨hx,rfl⟩)

theorem top_state {B : Q} (hp : B.PosSemidef) :
    ∃ (t : ℝ) (E : Q), IsDensity E ∧ (line t-B).PosSemidef ∧ B * E = (t:ℂ) • E := by
  let h := hp.isHermitian
  let U : Q := h.eigenvectorUnitary
  let D : Fin 2 → ℂ := fun i => h.eigenvalues i
  have hb : B = U * Matrix.diagonal D * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply] using h.spectral_theorem
  have hu : Uᴴ * U = 1 := h.eigenvectorUnitary.property.1
  have hu' : U * Uᴴ = 1 := h.eigenvectorUnitary.property.2
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ h.eigenvalues Finset.univ_nonempty
  let t := h.eigenvalues k
  let e : Fin 2 → ℂ := fun i => if i=k then 1 else 0
  have he : (Matrix.diagonal e).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro i
    simp only [e,Pi.zero_apply]
    split <;> simp
  refine ⟨t,U * Matrix.diagonal e * Uᴴ,⟨he.mul_mul_conjTranspose_same U,?_⟩,?_,?_⟩
  · rw [trace_mul_comm,←Matrix.mul_assoc,hu,Matrix.one_mul,trace_diagonal]
    simp [e]
  · have hd : (line t-Matrix.diagonal D).PosSemidef := by
      have heq : line t-Matrix.diagonal D = Matrix.diagonal (fun i => (t:ℂ)-D i) := by
        ext i j
        by_cases hij : i=j <;> simp [line,hij]
      rw [heq]
      apply Matrix.PosSemidef.diagonal
      intro i
      exact sub_nonneg.mpr (Complex.le_def.mpr ⟨hk i (Finset.mem_univ i),rfl⟩)
    have hl : U * (line t - Matrix.diagonal D) * Uᴴ = line t-B := by
      rw [Matrix.mul_sub,Matrix.sub_mul,← hb]
      simp only [line,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu']
    rw [← hl]
    exact hd.mul_mul_conjTranspose_same _
  · have hd : Matrix.diagonal D * Matrix.diagonal e = (t:ℂ) • Matrix.diagonal e := by
      rw [diagonal_mul_diagonal]
      ext i j
      by_cases hij : i=j
      · subst j
        by_cases hi : i=k <;> simp [D,t,e,hi]
      · simp [hij]
    rw [hb,← Matrix.mul_assoc, Matrix.mul_assoc _ Uᴴ, ←Matrix.mul_assoc Uᴴ,hu,
      Matrix.one_mul,Matrix.mul_assoc U,hd,Matrix.mul_smul,Matrix.smul_mul]

def Limited (K : A → Matrix O (Fin 2) ℂ) (T : Q) (f : ℝ) : Prop :=
  ∀ {B : Type} [Fintype B] (R : B → Matrix (Fin 2) O ℂ), KrausTracePreserving R →
    fidelity K R T ≤ f

theorem slack {K : A → Matrix O (Fin 2) ℂ} {F : Matrix O O ℂ}
    {T : Q} {f : ℝ} (hk : KrausTracePreserving K) (ht : IsDensity T)
    (hl : Limited K T f) (hf : IsBinaryEffect F) :
    ∃ (a : ℝ) (X Y : Q), X.PosSemidef ∧ Y.PosSemidef ∧
      X = line a - T * pull K F * T ∧ X + Y = line f - T*T := by
  have hp : (T * pull K F * T).PosSemidef := by
    simpa only [ht.1.isHermitian.eq] using (pull_pos K hf.1).mul_mul_conjTranspose_same T
  have hq : (T * pull K (1-F) * T).PosSemidef := by
    simpa only [ht.1.isHermitian.eq] using (pull_pos K hf.2).mul_mul_conjTranspose_same T
  obtain ⟨a,E,he,hx,heq⟩ := top_state hp
  obtain ⟨b,H,hh,hy,hhq⟩ := top_state hq
  obtain ⟨R,hr,hrq⟩ := two_branches K hf ht.1.isHermitian he hh
  have hb := hl R hr
  rw [hrq,trace_mul_comm E,trace_mul_comm H,heq,hhq,trace_smul,trace_smul,he.2,hh.2] at hb
  simp only [smul_eq_mul,mul_one,Complex.ofReal_re] at hb
  refine ⟨a,_,_,hx,hy.add (line_pos (sub_nonneg.mpr hb)),rfl,?_⟩
  rw [pull_sub hk,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
  simp only [line, Complex.ofReal_sub,Complex.ofReal_add,sub_smul,add_smul]
  abel

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Curvature
