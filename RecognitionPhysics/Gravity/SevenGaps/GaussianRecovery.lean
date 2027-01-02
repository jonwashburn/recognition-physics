import RecognitionPhysics.Gravity.SevenGaps.GaussianBoundary

/-!
# Recovering the scaled phase from imaginary boundary values

The imaginary limits exist for every finite real symmetric form.
Their matrix determines the whole scaled phase, including its nullspace.
The frequency and the form can still compensate for each other.
-/

noncomputable section

namespace RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery

open Matrix Filter Topology Title1QuantumGaussian GaussianCalibration GaussianModes GaussianBoundary
open RecognitionPhysics.Derivation.Constants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B R S : Matrix ι ι ℝ} {a b : ℝ}

def response (A : Matrix ι ι ℝ) (a : ℝ) (R : Matrix ι ι ℝ) : Prop :=
  ∀ i j, Tendsto (fun ε => (gaussTwoPoint A a ε i j).im) (𝓝[>] 0) (𝓝 (R i j))

omit [DecidableEq ι] in
theorem unique (h : response A a R) (k : response A a S) : R = S := by
  ext i j
  exact tendsto_nhds_unique (h i j) (k i j)

theorem exists_response (hA : Aᵀ = A) (a : ℝ) : ∃! R, response A a R := by
  obtain ⟨U,l,h⟩ := exists_orthoDiag (show (a • A)ᵀ = a • A by rw [Matrix.transpose_smul,hA])
  have hd : response A a (dual U l) := finite_imaginary hA h
  exact ⟨_, hd, fun _ hx => unique hx hd⟩

/-- The same operation at unit frequency recovers the scaled form. -/
theorem reverse_response (hA : Aᵀ = A) (hr : response A a R) :
    Rᵀ = R ∧ response R 1 (a • A) := by
  obtain ⟨U,l,h⟩ := exists_orthoDiag (show (a • A)ᵀ = a • A by rw [Matrix.transpose_smul,hA])
  have hd : response A a (dual U l) := finite_imaginary hA h
  rw [unique hr hd]
  have hs : (dual U l)ᵀ = dual U l := form_symmetric _ _
  refine ⟨hs, ?_⟩
  have hq : OrthoDiag ((1 : ℝ) • dual U l) U (fun k => (l k)⁻¹) := by
    rw [one_smul]
    exact form_diag h.orth _
  have hr2 : response (dual U l) 1 (dual U (fun k => (l k)⁻¹)) := finite_imaginary hs hq
  rwa [dual_twice h] at hr2

theorem attainable (R : Matrix ι ι ℝ) :
    (∃ A : Matrix ι ι ℝ, Aᵀ = A ∧ response A 1 R) ↔ Rᵀ = R := by
  constructor
  · rintro ⟨A,hA,hr⟩
    exact (reverse_response hA hr).1
  · intro hR
    obtain ⟨A,h,_⟩ := exists_response hR 1
    obtain ⟨hs,ht⟩ := reverse_response hR h
    rw [one_smul] at ht
    exact ⟨A,hs,ht⟩

theorem same_iff (hA : Aᵀ = A) (hB : Bᵀ = B) (hr : response A a R)
    (hs : response B b S) : R = S ↔ a • A = b • B := by
  constructor
  · intro he
    subst S
    exact unique (reverse_response hA hr).2 (reverse_response hB hs).2
  · intro he
    obtain ⟨hR,hr2⟩ := reverse_response hA hr
    obtain ⟨hS,hs2⟩ := reverse_response hB hs
    have hr3 := (reverse_response hR hr2).2
    have hs3 := (reverse_response hS hs2).2
    rw [one_smul, he] at hr3
    rw [one_smul] at hs3
    exact unique hr3 hs3

/-- At fixed positive damping the full complex data and the imaginary
boundary values distinguish precisely the same scaled forms. -/
theorem damping_iff (hA : Aᵀ = A) (hB : Bᵀ = B) (hr : response A a R)
    (hs : response B b S) {ε : ℝ} (hε : 0 < ε) :
    moments A a ε = moments B b ε ↔ R = S := by
  rw [same_iff hA hB hr hs]
  constructor
  · intro hm
    ext i j
    change a * A i j = b * B i j
    rw [← recover_product hA a hε, ← recover_product hB b hε, hm]
  · intro he
    apply same_moments hA hB hε
    intro i j
    exact congrArg (fun M => M i j) he

theorem zero_iff (hA : Aᵀ = A) (hr : response A a R) :
    R = 0 ↔ a = 0 ∨ A = 0 := by
  have h0 : (0 : Matrix ι ι ℝ)ᵀ = 0 := Matrix.transpose_zero
  have hz : response (0 : Matrix ι ι ℝ) 1 0 := by
    have ho : OrthoDiag ((1 : ℝ) • (0 : Matrix ι ι ℝ)) 1 (fun _ => 0) := by
      constructor <;> simp
    have e : dual (1 : Matrix ι ι ℝ) (fun _ => 0) = 0 := by simp [dual, form]
    have ht : response (0 : Matrix ι ι ℝ) 1 (dual 1 (fun _ => 0)) := finite_imaginary h0 ho
    rwa [e] at ht
  rw [same_iff hA h0 hr hz, smul_zero, smul_eq_zero]

/-- This uses the native product identity and reciprocal frequency. -/
theorem native_product (hA : Aᵀ = A) (hr : response A hbar⁻¹ R) (hs : response R 1 S) :
    (2 * Real.pi / Real.log 2) • S = kappa_einstein • A := by
  rw [unique hs (reverse_response hA hr).2, smul_smul, ← kappa_einstein_mul_hbar,
    mul_inv_cancel_right₀ (ne_of_gt hbar_pos)]

end RecognitionPhysics.Gravity.SevenGaps.GaussianRecovery

end
