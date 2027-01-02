import RecognitionPhysics.Derivation.Quantum.SharpUpdate
import RecognitionPhysics.Derivation.Quantum.UnitaryStep

/-!
# Two selective operations and the channel before selection

The input and output may differ in dimension. The two selectors are
single linear maps back to the input space, jointly complete on the
output space. The branch laws are the two sharp updates.
-/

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

def Normalized (a : A → ℂ) : Prop := ∑ i, a i * star (a i) = 1

/-- Each matrix of a selective corner is a scalar multiple of its projection. -/
theorem corner_coefficients {P : Matrix I I ℂ} {J : A → Matrix I I ℂ}
    (hP : P.IsHermitian) (hn : P ≠ 0) (h : Corner J P) :
    ∃ a : A → ℂ, Normalized a ∧ ∀ i, J i = a i • P := by
  have gram (i j k l : I) : ∑ t, J t i j * star (J t k l) = P i j * star (P k l) := by
    classical
    have ht := h (fun u v => if u = j then (if v = l then 1 else 0) else 0)
    conv_rhs at ht => rhs; rw [← hP.eq]
    have he := congrArg (fun M : Matrix I I ℂ => M i k) ht
    simpa [krausReport, Matrix.sum_apply, Matrix.mul_apply, ite_and, mul_ite, ite_mul] using he
  classical
  obtain ⟨r,s,hz⟩ := entry_ne_zero hn
  let a := fun t => J t r s / P r s
  have hs (t : A) : a t * P r s = J t r s := div_mul_cancel₀ _ hz
  refine ⟨a,?_,?_⟩
  · unfold Normalized
    apply mul_right_cancel₀ (mul_ne_zero hz (star_ne_zero.mpr hz))
    rw [Finset.sum_mul,one_mul]
    conv_rhs => rw [← gram r s r s]
    exact Finset.sum_congr rfl fun t _ => by rw [← hs,StarMul.star_mul]; ring
  · intro t
    ext i j
    let v := fun x => J x i j * P r s - J x r s * P i j
    have he (x : A) : v x * star (v x) =
        J x i j * star (J x i j) * (P r s * star (P r s)) -
        J x i j * star (J x r s) * (P r s * star (P i j)) -
        J x r s * star (J x i j) * (P i j * star (P r s)) +
        J x r s * star (J x r s) * (P i j * star (P i j)) := by
      simp only [v,star_sub,StarMul.star_mul]
      ring
    have hv : v ⬝ᵥ star v = 0 := by
      simp only [dotProduct, Pi.star_apply,he,Finset.sum_add_distrib,
        Finset.sum_sub_distrib,← Finset.sum_mul,gram]
      ring
    have ht : J t i j * P r s = J t r s * P i j :=
      sub_eq_zero.mp (congrFun (dotProduct_self_star_eq_zero.mp hv) t)
    apply mul_right_cancel₀ hz
    rw [ht, ← hs t, Matrix.smul_apply, smul_eq_mul]
    ring

variable [DecidableEq I] [DecidableEq O]

def select (E : Matrix I O ℂ) (K : A → Matrix O I ℂ) (i : A) := E * K i

def Realizes (P : Matrix I I ℂ) (K : A → Matrix O I ℂ)
    (E F : Matrix I O ℂ) : Prop :=
  Eᴴ * E + Fᴴ * F = 1 ∧ Corner (select E K) P ∧ Corner (select F K) (1-P)


variable {P Q : Matrix I I ℂ} {K : A → Matrix O I ℂ} {E F : Matrix I O ℂ}

/-- Neither trace preservation nor arbitrary Born probabilities are needed
    as premises for the two selected operations. -/
theorem realizes_iff (hP : P.IsHermitian) (hp : P * P = P) :
    Realizes P K E F ↔ Eᴴ*E + Fᴴ*F = 1 ∧ Silent (select E K) (1-P) ∧
      Silent (select F K) P ∧ Undisturbed P (select E K) (select F K) := by
  rw [characterization hP hp]
  rfl

theorem complete (h : Realizes P K E F) (hp : P * P = P) : KrausTracePreserving K := by
  have ht := trace_preserving h.2.1 h.2.2 hp
  rw [KrausTracePreserving,Fintype.sum_sum_type] at ht
  change (∑ i, (E * K i)ᴴ * (E * K i)) + (∑ i, (F * K i)ᴴ * (F * K i)) = 1 at ht
  rw [KrausTracePreserving, ← ht, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (K i)ᴴ * (Eᴴ*E + Fᴴ*F) * K i := by rw [h.1,Matrix.mul_one]
    _ = _ := by simp only [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

omit [DecidableEq I] in
/-- The two branch amplitudes land in orthogonal output subspaces. -/
theorem branch_isometry (hp : P*P = P) (hq : Q*P = 0) (hc : Eᴴ*E + Fᴴ*F = 1)
    {a b : A → ℂ} (ha : Normalized a)
    (he : ∀ i, E * K i = a i • P) (hf : ∀ i, F * K i = b i • Q) :
    E * (Eᴴ * P) = P ∧ F * (Eᴴ * P) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hn
    simp [Normalized,hn] at ha
  have h : K i * P = a i • (Eᴴ * P) := by
    calc
      _ = (Eᴴ*E + Fᴴ*F) * K i * P := by rw [hc,Matrix.one_mul]
      _ = _ := by
        rw [Matrix.add_mul, Matrix.mul_assoc Eᴴ, Matrix.mul_assoc Fᴴ, he,hf,
          Matrix.mul_smul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
          Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hp,hq,Matrix.mul_zero,
          smul_zero,add_zero]
  constructor
  · apply smul_right_injective (Matrix I I ℂ) hi
    dsimp only
    rw [← Matrix.mul_smul, ← h, ← Matrix.mul_assoc, he, Matrix.smul_mul,hp]
  · apply smul_right_injective (Matrix I I ℂ) hi
    dsimp only
    rw [← Matrix.mul_smul, ← h, ← Matrix.mul_assoc, hf, Matrix.smul_mul,hq,smul_zero,smul_zero]


def Frame (P : Matrix I I ℂ) (E F : Matrix I O ℂ) : Prop :=
  Eᴴ * E + Fᴴ * F = 1 ∧ E * (Eᴴ * P) = P ∧ F * (Eᴴ * P) = 0 ∧
  F * (Fᴴ * (1-P)) = 1-P ∧ E * (Fᴴ * (1-P)) = 0

theorem factor (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Realizes P K E F) :
    Frame P E F ∧ ∃ a b : A → ℂ, Normalized a ∧ Normalized b ∧
      ∀ i, K i = a i • (Eᴴ * P) + b i • (Fᴴ * (1-P)) := by
  obtain ⟨a,ha,he⟩ := corner_coefficients hP hn h.2.1
  obtain ⟨b,hb,hf⟩ := corner_coefficients (isHermitian_one.sub hP)
    (sub_ne_zero.mpr ho.symm) h.2.2
  change ∀ i, E * K i = a i • P at he
  change ∀ i, F * K i = b i • (1-P) at hf
  have hl := branch_isometry hp
    (show (1-P)*P = 0 by rw [Matrix.sub_mul, Matrix.one_mul,hp,sub_self]) h.1 ha he hf
  have hr := branch_isometry (complement_square hp)
    (show P*(1-P) = 0 by rw [Matrix.mul_sub, Matrix.mul_one,hp,sub_self])
    (add_comm _ _ |>.trans h.1) hb hf he
  refine ⟨⟨h.1,hl.1,hl.2,hr⟩,a,b,ha,hb,?_⟩
  intro i
  calc
    K i = (Eᴴ * E + Fᴴ * F) * K i := by rw [h.1,Matrix.one_mul]
    _ = _ := by rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, he,hf,
      Matrix.mul_smul, Matrix.mul_smul]

def embed (P : Matrix I I ℂ) (E F : Matrix I O ℂ) (u : ℂ) :=
  u • (Eᴴ * P) + Fᴴ * (1-P)

theorem frame_isometry (hP : P.IsHermitian) (hp : P * P = P) (h : Frame P E F)
    {u : ℂ} (hu : u * star u = 1) : (embed P E F u)ᴴ * embed P E F u = 1 := by
  have he : E * embed P E F u = u • P := by
    rw [embed, Matrix.mul_add, Matrix.mul_smul, h.2.1, h.2.2.2.2, add_zero]
  have hf : F * embed P E F u = 1-P := by
    rw [embed, Matrix.mul_add, Matrix.mul_smul, h.2.2.1, h.2.2.2.1, smul_zero, zero_add]
  rw [show (embed P E F u)ᴴ = star u • (P * E) + (1-P)*F by
    simp only [embed,conjTranspose_add,conjTranspose_smul,conjTranspose_mul,
      conjTranspose_conjTranspose,hP.eq,conjTranspose_sub,conjTranspose_one],
    Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc, Matrix.mul_assoc, he,hf,Matrix.mul_smul,
    smul_smul, mul_comm (star u),hu,one_smul,hp,complement_square hp,add_comm,sub_add_cancel]

end
end RecognitionPhysics.Derivation.Quantum.SharpCoherence
