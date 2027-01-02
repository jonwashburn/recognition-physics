import RecognitionPhysics.Derivation.Quantum.SharpDecoder

namespace RecognitionPhysics.Derivation.Quantum.SharpRate

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCriterion Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {I O A J N : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A] [Fintype J]
  [Fintype N] [DecidableEq N]

open scoped Kronecker Matrix.Norms.L2Operator

private theorem psd_trace_upper (G : Matrix I I ℂ) (hg : G.PosSemidef) :
    (G.trace.re • (1 : Matrix I I ℂ) - G).PosSemidef := by
  let d := hg.isHermitian.eigenvalues
  let U := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hg.isHermitian.eigenvectorUnitary
  have he : G = U (diagonal fun i => (d i : ℂ)) := hg.isHermitian.spectral_theorem
  have ht : G.trace.re = ∑ i, d i := by
    rw [hg.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.ofReal_re _
  have hd (i : I) : d i ≤ G.trace.re := by
    rw [ht]
    exact Finset.single_le_sum (fun j _ => hg.eigenvalues_nonneg j) (Finset.mem_univ i)
  let Δ := (G.trace.re : ℂ) • (1 : Matrix I I ℂ) - diagonal (fun i => (d i : ℂ))
  have hp : Δ.PosSemidef := by
    have h₀ : (G.trace.re : ℂ) • (1 : Matrix I I ℂ) =
        diagonal (fun _ => (G.trace.re : ℂ)) := by
      ext i j
      simp [Matrix.one_apply, diagonal_apply]
    unfold Δ
    rw [h₀, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    exact sub_nonneg.mpr (Complex.le_def.mpr ⟨hd i,rfl⟩)
  have h : (U Δ).PosSemidef := by
    unfold U
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
    exact hp.mul_mul_conjTranspose_same _
  unfold Δ at h
  rw [map_sub, map_smul, map_one, ← he] at h
  simpa using h


omit [DecidableEq A] [DecidableEq I] in
private theorem gram_positive (D : A → Matrix I I ℂ) : (gram D).PosSemidef :=
  Matrix.posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _

omit [DecidableEq A] [DecidableEq I] in
private theorem gram_report_trace (D : A → Matrix I I ℂ) (X : Matrix I I ℂ) :
    (krausReport D X).trace = (gram D * X).trace := by
  simp only [gram, krausReport, Matrix.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun _ _ => trace_mul_cycle _ _ _

omit [DecidableEq A] [DecidableEq I] in
private theorem gram_reference (D : A → Matrix I I ℂ) (d : ℕ) :
    gram (referenceKraus D d) = gram D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
  simp only [gram, referenceKraus, Matrix.kronecker, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
  ext ⟨i,r⟩ ⟨j,s⟩
  simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

set_option maxHeartbeats 550000 in
omit [DecidableEq A] in
theorem gram_reference_bound (D : A → Matrix I I ℂ) (d : ℕ) :
    ‖gram (referenceKraus D d)‖ ≤ (gram D).trace.re := by
  letI : CStarAlgebra (Matrix (I × Fin d) (I × Fin d) ℂ) := {}
  let G := gram D
  have hg : G.PosSemidef := gram_positive _
  have ht := (Complex.nonneg_iff.mp hg.trace_nonneg).1
  have hp := (psd_trace_upper G hg).kronecker
    (PosSemidef.one : (1 : Matrix (Fin d) (Fin d) ℂ).PosSemidef)
  have hgp := gram_positive (referenceKraus D d)
  apply (CStarAlgebra.norm_le_iff_le_algebraMap (gram (referenceKraus D d)) ht
    (nonneg_iff_posSemidef.mpr hgp)).mpr
  rw [gram_reference, Algebra.algebraMap_eq_smul_one, Matrix.le_iff]
  have he : G.trace.re • (1 : Matrix (I × Fin d) (I × Fin d) ℂ) -
      G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) =
      (G.trace.re • (1 : Matrix I I ℂ) - G) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    ext ⟨i,r⟩ ⟨j,s⟩
    by_cases h : r = s <;> simp [Matrix.one_apply, h]
  rw [he]
  exact hp


private theorem expectation_upper {H X : Matrix I I ℂ} (hh : H.IsHermitian)
    (hx : IsDensity X) : (H * X).trace.re ≤ ‖H‖ := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have h := hh.isSelfAdjoint.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one, Matrix.le_iff] at h
  have h' := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg h hx.1)).1
  simpa only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul, hx.2,
    Complex.sub_re, Complex.smul_re, Complex.one_re, smul_eq_mul, mul_one, sub_nonneg] using h'

private theorem anticommutator_upper {F G X : Matrix I I ℂ} (hf : IsBinaryEffect F)
    (hg : G.PosSemidef) (hx : IsDensity X) :
    ((F * G + G * F) * X).trace.re ≤ 2 * ‖G‖ := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have he : (F * G + G * F).IsHermitian := by
    simp only [IsHermitian, conjTranspose_add, conjTranspose_mul, hf.1.isHermitian.eq,
      hg.isHermitian.eq, add_comm]
  have hl := (CStarAlgebra.norm_le_one_iff_of_nonneg F
    (nonneg_iff_posSemidef.mpr hf.1)).mpr (Matrix.le_iff.mpr hf.2)
  apply (expectation_upper he hx).trans
  apply (norm_add_le _ _).trans
  rw [two_mul]
  apply add_le_add
  · simpa only [one_mul] using (norm_mul_le F G).trans
      (mul_le_mul_of_nonneg_right hl (norm_nonneg G))
  · simpa only [mul_one] using (norm_mul_le G F).trans
      (mul_le_mul_of_nonneg_left hl (norm_nonneg G))


omit [DecidableEq A] in
private theorem event_bound (D : A → Matrix I I ℂ) (X Y : Matrix I I ℂ)
    (hx : IsDensity X)
    (he : Y + Y - X - X = krausReport D X + krausReport D X -
      gram D * X - X * gram D) (F : Matrix I I ℂ) (hf : IsBinaryEffect F) :
    |(F * Y).trace.re - (F * X).trace.re| ≤ ‖gram D‖ := by
  let G := gram D
  have hg : G.PosSemidef := gram_positive D
  have hh := anticommutator_upper hf hg hx
  have hc : IsBinaryEffect (1 - F) := ⟨hf.2, by simpa using hf.1⟩
  have hu := anticommutator_upper hc hg hx
  have h₁ := effectProbability_nonneg D hx.1 hf.1
  have h₂ := effectProbability_nonneg D hx.1 hf.2
  unfold effectProbability at h₁ h₂
  rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, gram_report_trace, Complex.sub_re] at h₂
  have h := congrArg (fun M : Matrix I I ℂ => (F * M).trace.re) he
  have ht : (F * (X * G)).trace = (G * F * X).trace := by
    rw [trace_mul_cycle', Matrix.mul_assoc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_add,
    Matrix.add_mul, trace_add, trace_sub, Complex.add_re, Complex.sub_re, Matrix.mul_assoc] at hh hu h
  dsimp [G] at ht hh hu
  rw [ht, Matrix.mul_assoc (gram D)] at h
  exact abs_le.mpr ⟨by linarith only [hh,h₁,h], by linarith only [hu,h₂,h]⟩


omit [DecidableEq A] in
theorem residual_error (B : Matrix (A × I) (A × I) ℂ) (hb : B.IsHermitian)
    (ht : KrausTracePreserving (blocks B))
    (d : ℕ) (X : Matrix (I × Fin d) (I × Fin d) ℂ) (hx : IsDensity X)
    (F : Matrix (I × Fin d) (I × Fin d) ℂ) (hf : IsBinaryEffect F) :
    |(F * krausReport (referenceKraus (blocks B) d) X).trace.re - (F * X).trace.re| ≤
      residualMass B := by
  apply (event_bound _ _ _ hx (reference_variation B hb ht d X) F hf).trans
  apply (gram_reference_bound _ _).trans
  exact le_of_eq (by
    simp only [gram, trace_sum, Complex.re_sum, Fintype.sum_prod_type,
      residualMass, deviations, energy, blocks])

/-- One trace-preserving decoder restores the probabilities of all binary
events within this absolute error, including arbitrary finite references. -/
def Recovers (K : A → Matrix O I ℂ) (R : N → Matrix I O ℂ) (t : ℝ) : Prop :=
  KrausTracePreserving R ∧
  ∀ (d : ℕ) (X : Matrix (I × Fin d) (I × Fin d) ℂ), IsDensity X →
    ∀ (F : Matrix (I × Fin d) (I × Fin d) ℂ), IsBinaryEffect F →
      |(F * krausReport (referenceKraus R d)
        (krausReport (referenceKraus K d) X)).trace.re - (F * X).trace.re| ≤ t

/-- The decoder depends only on the channel. Every sharp family with a
positive projection-commutator gap gives a simultaneous error bound on
this same decoder. Neither the output dimension nor the number of Kraus
operators occurs in the bound. -/
theorem universal_decoder [Nonempty I] (K : A → Matrix O I ℂ) (hk : KrausTracePreserving K) :
    ∃ R : A ⊕ O → Matrix I O ℂ, KrausTracePreserving R ∧
      ∀ {J : Type} [Fintype J] (S : J → Matrix I I ℂ), Sharp S →
        ∀ κ : ℝ, 0 < κ → Gap S κ →
          ∀ (available : J → Set (Matrix O O ℂ)) (a c s : J → ℝ),
            ScoreData K S available a c s →
              Recovers K R (4 * deficit S c s / κ) := by
  obtain ⟨R,hb,hr,hp⟩ := polar_decoder (pack K)
  obtain ⟨i⟩ := ‹Nonempty I›
  have hd := decoder_complete R i hp
  refine ⟨decoder R i,hd,?_⟩
  intro J' fj S hs κ hκ hg available a c s hdata
  refine ⟨hd,?_⟩
  intro d X hx F hf
  rw [decoder_joint _ _ _ hr]
  apply (residual_error _ hb.isHermitian (blocks_complete K hk R hr) d X hx F hf).trans
  rw [le_div_iff₀ hκ, mul_comm]
  exact mass_bound K hk R hb hr hp hs hg hdata


/-- The positive gap is equivalent to the original scalar-commutant test. -/
theorem gap_iff [Nonempty I] (S : J → Matrix I I ℂ) :
    (∃ κ : ℝ, 0 < κ ∧ Gap S κ) ↔ ScalarJointCommutant S := by
  refine ⟨?_, exists_gap⟩
  rintro ⟨κ,hκ,hg⟩ X hx
  have hc (j : J) : positiveProjection (S j) * X = X * positiveProjection (S j) := by
    simp only [positiveProjection, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
      Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hx]
  have he : penalty S X = 0 := by simp [penalty, hc, energy]
  have hr := residual_gap hg X
  rw [he] at hr
  have hz : energy (residual X) = 0 := le_antisymm
    (nonpos_of_mul_nonpos_right hr hκ) (energy_nonneg _)
  exact ⟨_, sub_eq_zero.mp ((energy_zero_iff _).mp hz)⟩

/-- Quantitative stability of the scalar joint commutant criterion.
The same constant applies for all finite outputs, Kraus representations,
references, and families of available effects. The decoder is fixed
before the available sets, offsets, signed contrasts or scores are given. -/
theorem scalar_commutant_rate [Nonempty I] {S : J → Matrix I I ℂ}
    (hs : Sharp S) (hm : ScalarJointCommutant S) :
    ∃ κ : ℝ, 0 < κ ∧ Gap S κ ∧
      ∀ {O A : Type} [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
        (K : A → Matrix O I ℂ), KrausTracePreserving K →
          ∃ R : A ⊕ O → Matrix I O ℂ, KrausTracePreserving R ∧
            ∀ (available : J → Set (Matrix O O ℂ)) (a c s : J → ℝ),
              ScoreData K S available a c s →
                Recovers K R (4 * deficit S c s / κ) := by
  obtain ⟨κ,hκ,hg⟩ := exists_gap hm
  refine ⟨κ,hκ,hg,?_⟩
  intro O' A' fo eo fa ea K hk
  obtain ⟨R,hr,he⟩ := universal_decoder K hk
  exact ⟨R,hr,he S hs κ hκ hg⟩

end
end RecognitionPhysics.Derivation.Quantum.SharpRate

