import RecognitionPhysics.Derivation.Quantum.SharpCoherenceRange

/-! # Reading the remaining coherence by one further decision -/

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

open ErasedDecision BornBridge

variable [DecidableEq I] [DecidableEq O] {P X Y : Matrix I I ℂ}
  {E F : Matrix I O ℂ} {K : A → Matrix O I ℂ} {r : ℝ}

def successes (K : A → Matrix O I ℂ) (X Y : Matrix I I ℂ) : Set ℝ :=
  {s | ∃ G : Matrix O O ℂ, IsBinaryEffect G ∧ guessingSuccess K X Y G = s}

omit [DecidableEq O] in
theorem sector_contrast {V : Matrix O I ℂ}
    (he : krausReport (dephase P) X = krausReport (dephase P) Y)
    (h : ∀ Z, krausReport K Z = V * reduced P r Z * Vᴴ) (G : Matrix O O ℂ) :
    effectProbability K X G - effectProbability K Y G =
      r * ((G * (V * X * Vᴴ)).trace.re - (G * (V * Y * Vᴴ)).trace.re) := by
  rw [effectProbability,effectProbability,h,h,reduced,reduced,he]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,trace_add,
    trace_smul,Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

theorem success (ht : KrausTracePreserving K) (h : Form P K r)
    (hx : Pure X) (hy : Pure Y) (hxy : X * Y = 0)
    (he : krausReport (dephase P) X = krausReport (dephase P) Y) :
    IsGreatest (successes K X Y) ((1+r)/2) := by
  obtain ⟨hp,_,V,hv,hk⟩ := h
  constructor
  · let G := V * X * Vᴴ
    have hg : G.PosSemidef := hx.positive.mul_mul_conjTranspose_same V
    have hf (Z : Matrix I I ℂ) : G * (V * Z * Vᴴ) = V * (X * Z) * Vᴴ := by
      unfold G
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Vᴴ V,hv,Matrix.one_mul]
    have hi : G*G = G := (hf X).trans (by rw [hx.projection])
    have heff : IsBinaryEffect G := ⟨hg, projection_posSemidef
      (isHermitian_one.sub hg.isHermitian) (complement_square hi)⟩
    have hs := sector_contrast he hk G
    rw [hf,hf,hx.projection,hxy,Matrix.mul_zero,Matrix.zero_mul,trace_zero,
      trace_mul_cycle,hv,Matrix.one_mul,hx.trace_one,Complex.one_re,Complex.zero_re] at hs
    refine ⟨G,heff,?_⟩
    rw [guessingSuccess,effectProbability_complement K ht hy.trace_one]
    linarith only [hs]
  · rintro s ⟨G,hg,rfl⟩
    have hV : KrausTracePreserving (fun _ : Unit => V) := by simpa [KrausTracePreserving] using hv
    have hu := (effectProbability_bounds _ hV (show IsDensity X from ⟨hx.positive,hx.trace_one⟩) hg).2
    have hl := (effectProbability_bounds _ hV (show IsDensity Y from ⟨hy.positive,hy.trace_one⟩) hg).1
    simp only [effectProbability,krausReport,Fintype.sum_unique] at hu hl
    have hs := sector_contrast he hk G
    rw [guessingSuccess,effectProbability_complement K ht hy.trace_one]
    linarith only [hs,mul_le_mul_of_nonneg_left (sub_le_sub hu hl) hp]

/-- Pick one pair before the channel. Its optimal equal-prior guessing
    success determines the exact all-reference recovery error. -/
theorem one_decision (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1) :
    ∃ X Y : Matrix I I ℂ, Pure X ∧ Pure Y ∧ X * Y = 0 ∧
      krausReport (dephase P) X = krausReport (dephase P) Y ∧
      ∀ {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]
        {K : A → Matrix O I ℂ} {E F : Matrix I O ℂ}, Realizes P K E F →
          ∃ s : ℝ, IsGreatest (successes K X Y) s ∧ IsLeast (rates K) (1-s) ∧
            (FullRecoveryTarget K ↔ s = 1) := by
  obtain ⟨X,Y,hx,hy,hxy,he⟩ := erased_pair hP hp hn ho
  refine ⟨X,Y,hx,hy,hxy,he,?_⟩
  intro A O fa fo da do' K E F hk
  obtain ⟨ht,r,⟨hr,hu,hv⟩,_⟩ := selective_recovery hP hp hn ho hk
  refine ⟨_,success ht hr hx hy hxy he,?_,?_⟩
  · rwa [show 1-(1+r)/2 = (1-r)/2 by ring]
  · rw [hv]
    constructor <;> intro <;> linarith

end
end RecognitionPhysics.Derivation.Quantum.SharpCoherence
