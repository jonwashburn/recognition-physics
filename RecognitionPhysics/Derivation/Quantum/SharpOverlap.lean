import RecognitionPhysics.Derivation.Quantum.SharpSelectors

/-! # The one free overlap in a two-branch sharp update -/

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

def overlap (a b : A → ℂ) := ∑ i, a i * star (b i)

theorem reverse_overlap (a b : A → ℂ) : overlap b a = star (overlap a b) := by
  simp [overlap, star_sum, mul_comm]

theorem normalized_norm {a : A → ℂ} (ha : Normalized a) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℂ A)‖ = 1 := by
  let x : EuclideanSpace ℂ A := WithLp.toLp 2 a
  have h : (‖x‖ : ℂ)^2 = 1 := by
    have he := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
    rw [EuclideanSpace.inner_eq_star_dotProduct] at he
    exact he.symm.trans ha
  have hr : ‖x‖^2 = 1 := by exact_mod_cast h
  change ‖x‖ = 1
  nlinarith [norm_nonneg x]

theorem overlap_bound {a b : A → ℂ} (ha : Normalized a) (hb : Normalized b) :
    ‖overlap a b‖ ≤ 1 := by
  have he := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 b : EuclideanSpace ℂ A)
    (WithLp.toLp 2 a : EuclideanSpace ℂ A)
  rw [normalized_norm ha, normalized_norm hb,one_mul, EuclideanSpace.inner_eq_star_dotProduct] at he
  exact he

theorem polar (z : ℂ) : ∃ u : ℂ, u * star u = 1 ∧ z = (‖z‖ : ℂ) * u := by
  by_cases hz : z = 0
  · exact ⟨1,by simp,by simp [hz]⟩
  let u := z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    rw [show u = z / (‖z‖ : ℂ) by rfl, norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz)]
  refine ⟨u,?_,(mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))).symm⟩
  rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hu]
  norm_num

variable {K : A → Matrix O I ℂ} {V W : Matrix O I ℂ} {a b : A → ℂ}

omit [Fintype O] in
theorem report_formula (ha : Normalized a) (hb : Normalized b)
    (hk : ∀ i, K i = a i • V + b i • W) (X : Matrix I I ℂ) :
    krausReport K X =
      V * X * Vᴴ + W * X * Wᴴ +
      overlap a b • (V * X * Wᴴ) + star (overlap a b) • (W * X * Vᴴ) := by
  have h (i : A) : K i * X * (K i)ᴴ =
      (a i * star (a i)) • (V * X * Vᴴ) + (b i * star (b i)) • (W * X * Wᴴ) +
      (a i * star (b i)) • (V * X * Wᴴ) + (b i * star (a i)) • (W * X * Vᴴ) := by
    rw [hk]
    simp only [conjTranspose_add,conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul]
    module
  unfold Normalized at ha hb
  rw [← reverse_overlap]
  simp only [krausReport,h,Finset.sum_add_distrib,← Finset.sum_smul,ha,hb,one_smul,overlap]


variable [DecidableEq I] [DecidableEq O] {P : Matrix I I ℂ} {r : ℝ}
  {E F : Matrix I O ℂ}

def reduced (P : Matrix I I ℂ) (r : ℝ) (X : Matrix I I ℂ) :=
  (1-r) • krausReport (dephase P) X + r • X

def Form (P : Matrix I I ℂ) (K : A → Matrix O I ℂ) (r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ 1 ∧ ∃ V : Matrix O I ℂ, Vᴴ * V = 1 ∧
    ∀ X, krausReport K X = V * reduced P r X * Vᴴ

omit [Fintype O] [DecidableEq O] in
theorem embed_report (hP : P.IsHermitian) (hp : P * P = P)
    (E F : Matrix I O ℂ) {u : ℂ} (hu : u * star u = 1)
    (X : Matrix I I ℂ) (r : ℝ) :
    let V := Eᴴ * P
    let W := Fᴴ * (1-P)
    embed P E F u * reduced P r X * (embed P E F u)ᴴ =
      V * X * Vᴴ + W * X * Wᴴ +
      ((r:ℂ) * u) • (V * X * Wᴴ) + star ((r:ℂ) * u) • (W * X * Vᴴ) := by
  intro V W
  let U := embed P E F u
  have h₁ : U * P = u • V := by
    unfold U embed V
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,hp,
      Matrix.sub_mul, Matrix.one_mul, hp, sub_self, Matrix.mul_zero,add_zero]
  have h₂ : U * (1-P) = W := by
    unfold U embed W
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,complement_square hp,
      Matrix.mul_sub P, Matrix.mul_one, hp, sub_self, Matrix.mul_zero, smul_zero,zero_add]
  have ht : U * krausReport (dephase P) X * Uᴴ = V * X * Vᴴ + W * X * Wᴴ := by
    have h₃ : P * Uᴴ = star u • Vᴴ := by
      simpa only [conjTranspose_mul,hP.eq,conjTranspose_smul] using congrArg Matrix.conjTranspose h₁
    have h₄ : (1-P) * Uᴴ = Wᴴ := by
      simpa only [conjTranspose_mul,(isHermitian_one.sub hP).eq] using congrArg Matrix.conjTranspose h₂
    rw [dephase_report hP, Matrix.mul_add, Matrix.add_mul]
    simp only [← Matrix.mul_assoc U, h₁,h₂, Matrix.mul_assoc, h₃,h₄, Matrix.mul_smul,
      Matrix.smul_mul,smul_smul,hu,one_smul]
  change U * _ * Uᴴ = _
  rw [reduced,Matrix.mul_add,Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul,ht,show U = u • V + W by rfl]
  simp only [conjTranspose_add,conjTranspose_smul,Matrix.add_mul,Matrix.mul_add,
      Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,← Complex.coe_smul,
      StarMul.star_mul, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sub,Complex.ofReal_one]
  rw [show (starRingEnd ℂ) u * u = 1 by rw [mul_comm]; exact hu]
  module

/-- The modulus of the branch overlap is the surviving coherence. The
    phase has been included in the isometry. -/
theorem form_of_factor (hP : P.IsHermitian) (hp : P * P = P) (h : Frame P E F)
    (ha : Normalized a) (hb : Normalized b)
    (hk : ∀ i, K i = a i • (Eᴴ * P) + b i • (Fᴴ * (1-P))) :
    Form P K ‖overlap a b‖ := by
  obtain ⟨u,hu,he⟩ := polar (overlap a b)
  refine ⟨norm_nonneg _,overlap_bound ha hb,embed P E F u,frame_isometry hP hp h hu,?_⟩
  intro X
  rw [report_formula ha hb hk, embed_report hP hp E F hu X]
  conv_lhs => rw [he]

theorem classify (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Realizes P K E F) : ∃ r : ℝ, Form P K r := by
  obtain ⟨hf,a,b,ha,hb,hk⟩ := factor hP hp hn ho h
  exact ⟨_,form_of_factor hP hp hf ha hb hk⟩

end
end RecognitionPhysics.Derivation.Quantum.SharpCoherence
