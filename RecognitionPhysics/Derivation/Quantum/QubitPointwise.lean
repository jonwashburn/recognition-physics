import RecognitionPhysics.Derivation.Quantum.QubitOptimal

/-!
# Recovery at a specified pair of qubit scores

The success probabilities are the two oriented score suprema divided
by their absolute contrasts. The decoder below depends on the channel
alone. Each reading effect is centered and rescaled only for the proof.
-/

namespace RecognitionPhysics.Derivation.Quantum.QubitPointwise

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecoveryExamples
open SharpCriterion SharpRate QubitConstant Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]

def Budget (D t : ℝ) : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]
    (K : A → Matrix O (Fin 2) ℂ), KrausTracePreserving K →
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B)
      (R : B → Matrix (Fin 2) O ℂ), KrausTracePreserving R ∧
      ∀ (available : Bool → Set (Matrix O O ℂ)) (a c s : Bool → ℝ),
        ScoreData K qubitTests available a c s →
        (∑ j, (1 - s j / |c j|)) = D → Recovers K R t

def shrink (F : Matrix O O ℂ) (q : ℝ) :=
  q • F + ((1-q)/2) • (1 : Matrix O O ℂ)

omit [Fintype O] in
theorem shrink_hermitian {F : Matrix O O ℂ} (hf : F.IsHermitian) (q : ℝ) :
    (shrink F q).IsHermitian := by
  simp [shrink,Matrix.IsHermitian,hf.eq]

theorem energy_shrink (X : Matrix O (Fin 2) ℂ)
    {P N : Q} (hp : P.IsHermitian) (hp₂ : P * P = P) (hpn : P + N = 1)
    {F : Matrix O O ℂ} (hf : F.IsHermitian) (q : ℝ) :
    energy (shrink F q * X - X * P) =
    q^2 * energy (F * X - X * P) +
      q*(1-q) * (((1 - F) * (X * P * Xᴴ)).trace.re + (F * (X * N * Xᴴ)).trace.re) +
      ((1-q)/2)^2 * energy X := by
  have he : N = 1 - P := by rw [← hpn, add_sub_cancel_left]
  have h₁ (D : Matrix O O ℂ) (U : Q) :
      (D * (X * U * Xᴴ)).trace = (Xᴴ * (D * (X * U))).trace := trace_mul_cycle' _ _ _
  have h₃ (D : Matrix O (Fin 2) ℂ) :
      (P * (Xᴴ * D)).trace = (Xᴴ * (D * P)).trace := by
    rw [trace_mul_comm P, Matrix.mul_assoc]
  rw [h₁,h₁,he]
  simp only [energy,shrink,conjTranspose_sub,conjTranspose_mul,conjTranspose_add,
    conjTranspose_smul,star_trivial,hp.eq,hf.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc,
    trace_sub,trace_add,trace_smul,Complex.smul_re,smul_eq_mul,
    Complex.sub_re,Complex.add_re,h₃,hp₂]
  ring


omit [DecidableEq A] in
theorem shrunk_readout (K : A → Matrix O (Fin 2) ℂ) (hk : KrausTracePreserving K)
    (j : Bool) {F : Matrix O O ℂ} (hf : IsBinaryEffect F) (q : ℝ) :
    ∑ a, energy (shrink F q * K a - K a * readout j) ≤
    2*q * (1 - guessingSuccess K (readout j) (other j) F) + (1-q)^2 / 2 := by
  have hp : (readout j).IsHermitian := positiveProjection_hermitian (tests_sharp.hermitian j)
  have hp₂ : readout j * readout j = readout j := positiveProjection_idempotent (tests_sharp.involution j)
  have ha : readout j + other j = 1 := projections_add _
  have he := test_error K hk tests_sharp j hf
  rw [rank_one] at he
  change ∑ a, energy (F * K a - K a * readout j) ≤
    2 * 1 * (1 - guessingSuccess K (projectorState (readout j))
      (projectorState (other j)) F) at he
  simp only [projectorState,(readout_density j).2,(other_density j).2,inv_one,one_smul] at he
  have sum (E : Matrix O O ℂ) (U : Q) :
      ∑ a, (E * (K a * U * (K a)ᴴ)).trace.re = effectProbability K U E := by
    simp only [effectProbability,krausReport,Matrix.mul_sum,trace_sum,Complex.re_sum]
  have ht : ∑ a, energy (K a) = 2 := by
    unfold KrausTracePreserving at hk
    simp [energy,← Complex.re_sum,← trace_sum,hk]
  simp_rw [energy_shrink _ hp hp₂ ha hf.1.isHermitian q]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    ← Finset.mul_sum,Finset.sum_add_distrib,sum,sum,ht]
  rw [effectProbability_complement K hk (readout_density j).2]
  unfold guessingSuccess at he ⊢
  rw [effectProbability_complement K hk (other_density j).2] at he ⊢
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg q)]


omit [DecidableEq A] in
theorem compare_score (K : A → Matrix O (Fin 2) ℂ)
    {available : Bool → Set (Matrix O O ℂ)} {a c s : Bool → ℝ}
    (hd : ScoreData K qubitTests available a c s) (j : Bool) (q : ℝ) :
    ∃ F : Matrix O O ℂ, IsBinaryEffect F ∧
      q * (s j / |c j|) ≤ q * guessingSuccess K (readout j) (other j) F := by
  have hl := (hd j).2
  change IsLUB (orientedScores _ _ _ K (projectorState (readout j))
    (projectorState (other j))) (s j) at hl
  simp only [projectorState,(readout_density j).2,(other_density j).2,inv_one,one_smul] at hl
  rcases le_total 0 q with hq|hq
  · obtain ⟨F,hf,hm⟩ := exists_maximizing_effect K (readout j) (other j)
    refine ⟨F,hf,mul_le_mul_of_nonneg_left ?_ hq⟩
    apply (div_le_iff₀ (abs_pos.mpr (hd j).1)).mpr
    rw [mul_comm]
    apply hl.2
    rintro _ ⟨G,_,hg,rfl⟩
    rw [orientedScore_eq]
    exact mul_le_mul_of_nonneg_left (hm _ hg) (abs_nonneg _)
  · obtain ⟨v,hv⟩ := hl.nonempty
    have hv' := hl.1 hv
    obtain ⟨F,_,hf,rfl⟩ := hv
    rw [orientedScore_eq,mul_comm] at hv'
    exact ⟨F,hf,mul_le_mul_of_nonpos_left
      ((le_div_iff₀ (abs_pos.mpr (hd j).1)).mpr hv') hq⟩

def loss (B : Matrix (A × Fin 2) (A × Fin 2) ℂ) (P : Q) :=
  ∑ x, ∑ y, energy (P * blockAt B x y - blockAt B x y * P)

theorem axis_bound (K : A → Matrix O (Fin 2) ℂ) (hk : KrausTracePreserving K)
    (R : Matrix (A × Fin 2) O ℂ)
    (hb : (R * pack K).PosSemidef) (hr : Rᴴ * R * pack K = pack K)
    (hp : Rᴴ * R * (Rᴴ * R) = Rᴴ * R)
    {available : Bool → Set (Matrix O O ℂ)} {a c s : Bool → ℝ}
    (hd : ScoreData K qubitTests available a c s) (j : Bool) :
    loss (R * pack K) (readout j) ≤ 1 - (2 * (s j / |c j|) - 1)^2 := by
  let q := 2 * (s j / |c j|) - 1
  obtain ⟨F,hf,he⟩ := compare_score K hd j q
  apply (block_estimate K R hb hr hp _ _ (shrink_hermitian hf.1.isHermitian q)
    (readout_density j).1.isHermitian).trans
  have h := shrunk_readout K hk j hf q
  unfold q at *
  linarith only [he,h]


/-- Even an unmeasured axis has nonnegative recovered correlation.
Use the constant half-probability effect on that axis. -/
theorem third_bound (K : A → Matrix O (Fin 2) ℂ) (hk : KrausTracePreserving K)
    (R : Matrix (A × Fin 2) O ℂ)
    (hb : (R * pack K).PosSemidef) (hr : Rᴴ * R * pack K = pack K)
    (hp : Rᴴ * R * (Rᴴ * R) = Rᴴ * R) :
    loss (R * pack K) ground ≤ 1 := by
  have h₀ : (0 : Matrix O O ℂ).IsHermitian := by simp
  apply (block_estimate K R hb hr hp _ _ (shrink_hermitian h₀ 0)
    ground_density.1.isHermitian).trans
  have hsq : ground * ground = ground :=
    positiveProjection_idempotent (show axis * axis = 1 by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [axis,Matrix.mul_apply,Fin.sum_univ_two])
  have ha : ground + excited = 1 := projections_add _
  have ht : ∑ a, energy (K a) = 2 := by
    unfold KrausTracePreserving at hk
    simp [energy,← Complex.re_sum,← trace_sum,hk]
  simp_rw [energy_shrink _ ground_density.1.isHermitian hsq ha h₀ 0]
  simp only [ne_eq,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,zero_mul,zero_add]
  rw [← Finset.mul_sum,ht]
  norm_num

theorem four_entries (X : Q) :
    energy X = ((X 0 0).re^2 + (X 0 0).im^2) + ((X 1 0).re^2 + (X 1 0).im^2) +
      (((X 0 1).re^2 + (X 0 1).im^2) + ((X 1 1).re^2 + (X 1 1).im^2)) := by
  simp [energy,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,pow_two]

set_option maxHeartbeats 550000 in
theorem pauli_identity (X : Q) :
    2 * energy (SharpRate.residual X) =
    energy (readout false * X - X * readout false) +
    energy (readout true * X - X * readout true) +
    energy (ground * X - X * ground) := by
  simp only [four_entries]
  norm_num [readout,qubitTests,qubitZ,qubitX,ground,axis,positiveProjection,
    SharpRate.residual,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two]
  ring

omit [DecidableEq A] in
theorem mass_tests (B : Matrix (A × Fin 2) (A × Fin 2) ℂ) :
    residualMass B ≤ loss B (readout false) + loss B (readout true) ∧
    2 * residualMass B = loss B (readout false) + loss B (readout true) + loss B ground := by
  constructor
  · simp only [loss,← Finset.sum_add_distrib,residualMass]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    have h := residual_gap gap_one (blockAt B x y)
    rw [one_mul,penalty,Fintype.sum_bool,add_comm] at h
    exact h
  · simp only [residualMass,Finset.mul_sum,pauli_identity,loss,Finset.sum_add_distrib]


omit [DecidableEq A] in
theorem noise_mass (B : Matrix (A × Fin 2) (A × Fin 2) ℂ) (hb : B.IsHermitian)
    (d : ℕ) :
    SharpRate.gram (referenceKraus (deviations B) d) = (residualMass B / 2) • 1 := by
  have h := paired_gram B hb
  have he : SharpRate.gram (deviations B) = (residualMass B / 2) • 1 := by
    apply_fun (fun M : Q => (2 : ℝ)⁻¹ • M) at h
    simpa only [← two_smul ℝ,smul_smul,inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_smul,inv_mul_eq_div] using h
  have ext (D : A × A → Q) :
      SharpRate.gram (referenceKraus D d) =
      SharpRate.gram D ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    simp only [SharpRate.gram,referenceKraus,Matrix.kronecker,conjTranspose_kronecker,
      conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]
    ext ⟨i,r⟩ ⟨j,s⟩
    simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]
  rw [ext,he,Matrix.smul_kronecker,Matrix.one_kronecker_one]

omit [DecidableEq A] in
theorem noisy_event (D : A → Matrix O O ℂ)
    (X Y : Matrix O O ℂ) (hx : IsDensity X) (hy : Y.trace = 1) (e : ℝ)
    (he : Y + Y - X - X = krausReport D X + krausReport D X - (e • 1) * X - X * (e • 1))
    (F : Matrix O O ℂ) (hf : IsBinaryEffect F) :
    |(F * Y).trace.re - (F * X).trace.re| ≤ e := by
  have h (P : Matrix O O ℂ) (hp : P.PosSemidef) :
      -(e * (P * X).trace.re) ≤ (P * Y).trace.re - (P * X).trace.re := by
    have t := congrArg (fun M => (P * M).trace.re) he
    simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,trace_add,trace_sub,trace_smul,Complex.smul_re,
      Complex.add_re,Complex.sub_re,smul_eq_mul] at t
    have a := effectProbability_nonneg D hx.1 hp
    unfold effectProbability at a
    linarith only [a,t]
  have hn := h 1 PosSemidef.one
  have hl := h F hf.1
  have hu := h (1-F) hf.2
  have a := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hf.1 hx.1)).1
  have b := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hf.2 hx.1)).1
  simp only [Matrix.sub_mul,one_mul,trace_sub,Complex.sub_re,hx.2,hy,Complex.one_re] at hn hu b
  have hz : 0 ≤ e := by linarith only [hn]
  exact abs_le.mpr ⟨by linarith only [hl,mul_nonneg hz b],by linarith only [hu,mul_nonneg hz a]⟩


def curve (D : ℝ) := min (1 - (1-D)^2) ((3 - 2 * (1-D)^2) / 4)

def twoScores (u v : ℝ) :=
  let T := (2*u-1)^2 + (2*v-1)^2
  min (1 - T/2) ((3-T)/4)

theorem scores_curve (u v : ℝ) :
    twoScores u v + (u-v)^2 / 2 ≤ curve ((1-u)+(1-v)) := by
  unfold twoScores curve
  dsimp only
  apply le_min
  · apply (add_le_add_left (min_le_left _ _) _).trans
    linarith only [sq_nonneg (u-v)]
  · apply (add_le_add_left (min_le_right _ _) _).trans
    linarith

theorem polar_two_scores (K : A → Matrix O (Fin 2) ℂ) (hk : KrausTracePreserving K) :
    ∃ R : A ⊕ O → Matrix (Fin 2) O ℂ, KrausTracePreserving R ∧
      ∀ (available : Bool → Set (Matrix O O ℂ)) (a c s : Bool → ℝ),
        ScoreData K qubitTests available a c s →
          Recovers K R (twoScores (s false / |c false|) (s true / |c true|)) := by
  obtain ⟨R,hb,hr,hp⟩ := polar_decoder (pack K)
  have hd := decoder_complete R 0 hp
  refine ⟨decoder R 0,hd,?_⟩
  intro available a c s hdata
  have hz := axis_bound K hk R hb hr hp hdata false
  have hx := axis_bound K hk R hb hr hp hdata true
  have hy := third_bound K hk R hb hr hp
  have hm := mass_tests (R * pack K)
  have hu : residualMass (R * pack K) / 2 ≤
      twoScores (s false / |c false|) (s true / |c true|) := by
    apply le_min
    · linarith only [hx,hz,hm.1]
    · linarith only [hx,hz,hy,hm.2]
  refine ⟨hd,?_⟩
  intro d X hX F hf
  rw [decoder_joint _ _ _ hr]
  have ht := blocks_complete K hk R hr
  have ht' := krausReport_trace _ (referenceKraus_complete _ ht d) X
  rw [hX.2] at ht'
  have he := reference_variation _ hb.isHermitian ht d X
  dsimp only at he
  rw [noise_mass _ hb.isHermitian] at he
  exact (noisy_event _ _ _ hX ht' _ he F hf).trans hu


/-- Uniform in the output and references, for any set of available
effects. In particular the same decoder handles deficits above one. -/
theorem pointwise_upper (D : ℝ) : Budget D (curve D) := by
  intro A O fa fo da do' K hk
  obtain ⟨R,hr,h⟩ := polar_two_scores K hk
  refine ⟨A ⊕ O,inferInstance,inferInstance,R,hr,?_⟩
  intro available a c s hdata he
  rw [Fintype.sum_bool,add_comm] at he
  have hu := scores_curve (s false / |c false|) (s true / |c true|)
  rw [he] at hu
  refine ⟨hr,?_⟩
  intro d X hx F hf
  apply ((h _ _ _ _ hdata).2 d X hx F hf).trans
  exact le_trans (le_add_of_nonneg_right (by positivity)) hu

omit [DecidableEq A] in
/-- Exact score data for a singleton family of available effects. -/
theorem singleton_data (K : A → Matrix O (Fin 2) ℂ)
    (F : Bool → Matrix O O ℂ) (hf : ∀ j, IsBinaryEffect (F j)) (s : Bool → ℝ)
    (he : ∀ j, guessingSuccess K (readout j) (other j) (F j) = s j) :
    ScoreData K qubitTests (fun j => {F j}) (fun _ => 0) (fun _ => 1) s := by
  intro j
  refine ⟨one_ne_zero,IsGreatest.isLUB ?_⟩
  change IsGreatest (orientedScores {F j} 0 1 K (projectorState (readout j))
    (projectorState (other j))) (s j)
  simp only [projectorState,(readout_density j).2,(other_density j).2,inv_one,one_smul]
  refine ⟨⟨F j,rfl,hf j,?_⟩,?_⟩
  · rw [orientedScore_eq,abs_one,one_mul,he]
  · rintro _ ⟨G,hg,_,rfl⟩
    have hz : G = F j := hg
    rw [hz,orientedScore_eq,abs_one,one_mul,he]


omit [DecidableEq A] in
theorem reading_formula (K : A → Q) (hk : KrausTracePreserving K)
    (j : Bool) (F : Q) :
    guessingSuccess K (readout j) (other j) F =
      (1 + (F * krausReport K (qubitTests j)).trace.re) / 2 := by
  have he : krausReport K (qubitTests j) =
      krausReport K (readout j) - krausReport K (other j) := by
    rw [← projections_sub (qubitTests j)]
    simp only [readout,other,krausReport,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]
  rw [guessingSuccess,effectProbability_complement _ hk (other_density j).2,he,
    Matrix.mul_sub,trace_sub,Complex.sub_re]
  unfold effectProbability
  ring

omit [DecidableEq A] in
theorem reverse_reading {K : A → Q} (hk : KrausTracePreserving K) (j : Bool) (F : Q) :
    guessingSuccess K (readout j) (other j) (1-F) =
      1 - guessingSuccess K (readout j) (other j) F := by
  rw [guessingSuccess,guessingSuccess,effectProbability_complement _ hk (readout_density j).2,
    effectProbability_complement _ hk (other_density j).2,
    effectProbability_complement _ hk (other_density j).2]
  ring

/-- Restricted sets may allow only the reverse of an informative
measurement. This also realizes the reflected deficit. -/
theorem budget_symmetric {D t : ℝ} (h : Budget D t)
    {K : A → Q} (hk : KrausTracePreserving K) {F : Bool → Q}
    (hf : ∀ j, IsBinaryEffect (F j)) (q : ℝ)
    (hs : ∀ j, guessingSuccess K (readout j) (other j) (F j) = (1+q)/2)
    (he : |1-D| = q) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (R : B → Q), Recovers K R t := by
  obtain ⟨B,fb,db,R,_,hr⟩ := h K hk
  refine ⟨B,fb,db,R,?_⟩
  rcases le_total D 1 with hl|hu
  · apply hr _ _ _ _ (singleton_data K F hf _ hs)
    rw [deficit_eq,← he,abs_of_nonneg (sub_nonneg.mpr hl)]
    ring
  · have ht (j) : guessingSuccess K (readout j) (other j) (1-F j) = (1 + -q)/2 := by
      rw [reverse_reading hk,hs]
      ring
    have hF (j) : IsBinaryEffect (1-F j) := ⟨(hf j).2,by simpa using (hf j).1⟩
    apply hr _ _ _ _ (singleton_data K _ hF _ ht)
    rw [deficit_eq,← he,abs_of_nonpos (sub_nonpos.mpr hu)]
    ring

/-- A pointwise lower bound witnessed by the published damping family. -/
theorem damping_lower {D t : ℝ} (h : Budget D t) (hd : |1-D| ≤ 1) :
    (1-|1-D| * |1-D|)/(2-|1-D| * |1-D|) ≤ t := by
  let q := |1-D|
  have hq : 0 ≤ q := abs_nonneg _
  have hscore (j) : guessingSuccess (damp q) (readout j) (other j) (readout j) = (1+q)/2 := by
    have hr : readout j * qubitTests j = readout j := by
      unfold readout positiveProjection
      rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, tests_sharp.involution j, add_comm]
    rw [reading_formula _ (damp_tp hq hd),damp_tests hq hd, Matrix.mul_smul,hr,trace_smul,
      (readout_density j).2,Complex.smul_re,Complex.one_re,smul_eq_mul,mul_one]
  obtain ⟨B,fb,db,R,hr⟩ := budget_symmetric h (damp_tp hq hd) readout_effect q hscore rfl
  exact recovery_floor hq hd R hr

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise
