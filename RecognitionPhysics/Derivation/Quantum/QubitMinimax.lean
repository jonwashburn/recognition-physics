import RecognitionPhysics.Derivation.Quantum.QubitPositive
import RecognitionPhysics.Derivation.Quantum.QubitComponent
import RecognitionPhysics.Derivation.Quantum.QubitDampingProbe

/-!
# One density can rule out every decoder

At a proposed error threshold one may test recovery separately at each
qubit density. The decoder in each such test can depend on the density.
Passing all of them gives one decoder that works on all joint states
and all effects with every finite reference.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix Reflection
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A B O : Type} [Fintype A] [Fintype B] [Fintype O] [DecidableEq O]

/-- The probability of passing a projection onto the original purification. -/
def fidelity (K : A → Matrix O (Fin 2) ℂ) (R : B → Matrix (Fin 2) O ℂ) (T : Q) :=
  size (fun j => (compose R K j * T).trace)

omit [DecidableEq O] in
theorem probe_fidelity (K : A → Matrix O (Fin 2) ℂ)
    (R : B → Matrix (Fin 2) O ℂ) (M : Q) :
    (probe M * krausReport (referenceKraus R 2)
      (krausReport (referenceKraus K 2) (probe M))).trace.re =
        fidelity K R (M*Mᴴ) := by
  rw [← report_compose,← reference_compose]
  simp only [krausReport,referenceKraus,Matrix.mul_sum,trace_sum,Complex.re_sum,
    fidelity,size]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.kronecker,Damping.probe_single,Damping.sq,mul_comm]

theorem probe_floor [DecidableEq A] [DecidableEq B]
    {K : A → Matrix O (Fin 2) ℂ} {R : B → Matrix (Fin 2) O ℂ}
    {t : ℝ} (h : Recovers K R t) {T : Q} (ht : IsDensity T) : 1-t ≤ fidelity K R T := by
  obtain ⟨M,hm⟩ : ∃ M : Q, T = Mᴴ * M :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr ht.1)
  have he : Mᴴ * (Mᴴ)ᴴ = T := by rw [conjTranspose_conjTranspose,← hm]
  obtain ⟨hd,hf,hp⟩ := probe_pure Mᴴ (by rw [he,ht.2])
  have hh := h.2 2 (probe Mᴴ) hd (probe Mᴴ) hf
  rw [probe_fidelity,he,hp,hd.2,Complex.one_re] at hh
  linarith only [(abs_le.mp hh).1]

theorem trace_part (L : A → Q) (c : A → ℂ) (T : Q) :
    (part L c * T).trace.re = ∑ a, (star (c a) * (L a * T).trace).re := by
  simp only [part,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,Complex.re_sum]

theorem normalized (L : A → Q) (T : Q) {r : ℝ} (hr : 0 < r)
    (he : size (fun j => (L j * T).trace) = r^2) :
    ∃ c : A → ℂ, size c ≤ 1 ∧ (part L c * T).trace.re = r := by
  let c (j : A) := r⁻¹ • (L j * T).trace
  refine ⟨c,?_,?_⟩
  · have hx : size c = r⁻¹ * (r⁻¹ * size (fun j => (L j * T).trace)) := by
      simp only [size,c,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
        Complex.smul_re,smul_eq_mul,Finset.mul_sum]
    rw [hx,he]
    exact le_of_eq (by field_simp)
  · rw [trace_part]
    have hx := congrArg (fun x => r⁻¹ * x) he
    simp only [size,Finset.mul_sum] at hx
    simp only [c,star_smul,star_trivial,smul_mul_assoc,Complex.smul_re,smul_eq_mul]
    rw [hx]
    field_simp

theorem failure {K : A → Matrix O (Fin 2) ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hz : r • (1 : Q) ∉ body K) :
    ∃ T : Q, IsDensity T ∧ ∀ {B : Type} [Fintype B] (R : B → Matrix (Fin 2) O ℂ),
      KrausTracePreserving R → fidelity K R T < r^2 := by
  obtain ⟨T,ht,h⟩ := density_separates K hr hz
  refine ⟨T,ht,?_⟩
  intro B fb R hR
  have hr' : 0 < r := by simpa using h _ (zero_mem K)
  by_contra! hf
  have hp : 0 < fidelity K R T := (sq_pos_of_pos hr').trans_le hf
  have hv := Real.sqrt_pos.mpr hp
  obtain ⟨c,hc,he⟩ := normalized (compose R K) T hv (Real.sq_sqrt hp.le).symm
  have hx := h _ (part_mem K hR hc)
  rw [he] at hx
  nlinarith only [hf, Real.sq_sqrt hp.le, mul_pos (sub_pos.mpr hx) (add_pos hr' hv)]

def Passes (K : A → Matrix O (Fin 2) ℂ) (t : ℝ) : Prop :=
  ∀ T : Q, IsDensity T →
    ∃ (B : Type) (_ : Fintype B) (R : B → Matrix (Fin 2) O ℂ),
      KrausTracePreserving R ∧ 1-t ≤ fidelity K R T

def Works [DecidableEq A] (K : A → Matrix O (Fin 2) ℂ) (t : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
    (R : B → Matrix (Fin 2) O ℂ), Recovers K R t

theorem passes_of_works [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ} {t : ℝ}
    (h : Works K t) : Passes K t := by
  obtain ⟨B,fb,db,R,hr⟩ := h
  exact fun _ ht => ⟨B,fb,R,hr.1,probe_floor hr ht⟩

theorem body_of_passes {K : A → Matrix O (Fin 2) ℂ} {r : ℝ}
    (hr : 0 ≤ r) (h : Passes K (1-r^2)) : r • (1 : Q) ∈ body K := by
  by_contra hz
  obtain ⟨T,ht,hT⟩ := failure hr hz
  obtain ⟨B,fb,R,hR,hf⟩ := h T ht
  rw [sub_sub_cancel] at hf
  exact (hT R hR).not_ge hf

/-- The original all-reference guarantee and the density-by-density
    condition have opposite quantifier orders. Their thresholds agree. -/
theorem minimax [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ} (hk : KrausTracePreserving K)
    {t : ℝ} (ht : t ≤ 1) : Works K t ↔ Passes K t := by
  refine ⟨passes_of_works,?_⟩
  intro h
  let r := Real.sqrt (1-t)
  have he : t = 1-r^2 := by rw [show r^2 = 1-t from Real.sq_sqrt (sub_nonneg.mpr ht),sub_sub_cancel]
  rw [he] at h ⊢
  obtain ⟨R,hr⟩ := recover_body hk (body_of_passes (Real.sqrt_nonneg _) h)
  exact ⟨_,inferInstance,inferInstance,R,hr⟩

/-- A semidefinite feasibility test with a single matrix of size
    |A| + 2 |O| for a channel with |A| Kraus matrices and |O| outputs. -/
theorem gram_iff [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ}
    (hk : KrausTracePreserving K) {r : ℝ} (hr : 0 ≤ r) :
    Works K (1-r^2) ↔ r • (1 : Q) ∈ body K := by
  refine ⟨fun h => body_of_passes hr (passes_of_works h),fun h => ?_⟩
  obtain ⟨R,hR⟩ := recover_body hk h
  exact ⟨_,inferInstance,inferInstance,R,hR⟩

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax
