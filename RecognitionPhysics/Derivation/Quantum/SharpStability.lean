import RecognitionPhysics.Derivation.Quantum.SharpCriterion
import RecognitionPhysics.Consciousness.SupremumConsequentialDecisionRecovery

namespace RecognitionPhysics.Derivation.Quantum.SharpStability

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCriterion Matrix
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {I O A B J : Type} [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O] [Fintype A] [Fintype B]

open scoped Matrix.Norms.L2Operator
variable [DecidableEq A] [DecidableEq B]

/-- The squared distance between the two Kraus isometries is the operator
norm of this positive matrix. The Kraus labels must be aligned. -/
def differenceGram (K L : A → Matrix O I ℂ) : Matrix I I ℂ :=
  ∑ a, (K a - L a)ᴴ * (K a - L a)

omit [DecidableEq I] [DecidableEq O] [DecidableEq A] in
private theorem differenceGram_nonneg (K L : A → Matrix O I ℂ) :
    0 ≤ differenceGram K L :=
  Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.posSemidef_sum _ (fun _ _ => Matrix.posSemidef_conjTranspose_mul_self _))

omit [DecidableEq O] [DecidableEq A] in
private theorem difference_mass (K L : A → Matrix O I ℂ) (t : ℝ)
    (h : ‖differenceGram K L‖ ≤ t ^ 2) {X : Matrix I I ℂ} (hx : X.PosSemidef) :
    (krausReport (K - L) X).trace.re ≤ t ^ 2 * X.trace.re := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  have hle := (CStarAlgebra.norm_le_iff_le_algebraMap _
    (sq_nonneg t) (differenceGram_nonneg K L)).mp h
  rw [Algebra.algebraMap_eq_smul_one] at hle
  have hpos := (Complex.nonneg_iff.mp
    (trace_mul_posSemidef_nonneg (Matrix.le_iff.mp hle) hx)).1
  have he : (krausReport (K - L) X).trace = (differenceGram K L * X).trace := by
    simp only [krausReport, differenceGram, Matrix.sum_mul, Matrix.trace_sum, Pi.sub_apply]
    exact Finset.sum_congr rfl (fun _ _ => Matrix.trace_mul_cycle _ _ _)
  rw [he]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul] at hpos
  exact sub_nonneg.mp hpos

private theorem reference_trace (K : A → Matrix O I ℂ) (d : ℕ)
    (X : Matrix (I × Fin d) (I × Fin d) ℂ) :
    (krausReport (referenceKraus K d) X).trace =
      ∑ r : Fin d, (krausReport K (fun i j => X (i,r) (j,r))).trace := by
  unfold Matrix.trace
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← reference_slice K d X r r]
  rfl

private theorem reference_difference_mass (K L : A → Matrix O I ℂ) (t : ℝ)
    (h : ‖differenceGram K L‖ ≤ t ^ 2) (d : ℕ)
    {X : Matrix (I × Fin d) (I × Fin d) ℂ} (hx : IsDensity X) :
    (krausReport (referenceKraus (K - L) d) X).trace.re ≤ t ^ 2 := by
  rw [reference_trace, Complex.re_sum]
  have he : ∑ r : Fin d, (X.submatrix (fun i => (i,r)) (fun i => (i,r))).trace.re = 1 := by
    rw [← Complex.re_sum]
    have hh := hx.2
    unfold Matrix.trace at *
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hh
    simpa using congrArg Complex.re hh
  calc
    _ ≤ ∑ r : Fin d, t ^ 2 * (X.submatrix (fun i => (i,r)) (fun i => (i,r))).trace.re :=
      Finset.sum_le_sum fun r _ => difference_mass K L t h (hx.1.submatrix (fun i => (i,r)))
    _ = _ := by rw [← Finset.mul_sum, he, mul_one]

private def twist (t : ℝ) (K L : A → Matrix O I ℂ) :=
  fun a => (1 + t) • K a - L a

omit [Fintype O] [DecidableEq I] [DecidableEq O] [DecidableEq A] in
private theorem twist_report (t : ℝ) (K L : A → Matrix O I ℂ) (X : Matrix I I ℂ) :
    krausReport (twist t K L) X =
      (1 + t) • krausReport (K - L) X +
      (t * (1 + t)) • krausReport K X - t • krausReport L X := by
  simp only [krausReport, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [twist, Pi.sub_apply, conjTranspose_sub, conjTranspose_smul, star_trivial,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]
  module

omit [DecidableEq A] in
private theorem twist_bound (K L : A → Matrix O I ℂ)
    (p : Matrix O O ℂ →ₗ[ℝ] ℝ)
    (hp : ∀ Y : Matrix O O ℂ, Y.PosSemidef → 0 ≤ p Y ∧ p Y ≤ Y.trace.re)
    (t : ℝ) (ht : 0 < t) {X : Matrix I I ℂ} (hx : X.PosSemidef)
    (hk : (krausReport K X).trace.re = 1) (hl : (krausReport L X).trace.re = 1)
    (hd : (krausReport (K - L) X).trace.re ≤ t ^ 2) :
    |p (krausReport K X) - p (krausReport L X)| ≤ t := by
  have hmass (U V : A → Matrix O I ℂ) (hu : (krausReport U X).trace.re = 1)
      (hv : (krausReport V X).trace.re = 1)
      (hd' : (krausReport (U - V) X).trace.re ≤ t ^ 2) :
      (krausReport (twist t U V) X).trace.re ≤ t ^ 2 * (2 + t) := by
    rw [twist_report, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, Complex.sub_re, Complex.add_re]
    simp only [Complex.smul_re, smul_eq_mul]
    rw [hu, hv]
    linarith [mul_le_mul_of_nonneg_left hd' (show 0 ≤ 1 + t by positivity)]
  have hs : krausReport (L - K) X = krausReport (K - L) X := by
    rw [← neg_sub K L]
    simp only [krausReport, Pi.neg_apply, conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h₁ := hp _ (krausReport_posSemidef (twist t K L) hx)
  have h₂ := hp _ (krausReport_posSemidef (twist t L K) hx)
  have h₃ := h₁.2.trans (hmass K L hk hl hd)
  have h₄ := h₂.2.trans (hmass L K hl hk (by rw [hs]; exact hd))
  have hdiff :
      p (krausReport (twist t K L) X) - p (krausReport (twist t L K) X) =
        t * (2 + t) * (p (krausReport K X) - p (krausReport L X)) := by
    rw [twist_report, twist_report, hs]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < t * (2 + t) by positivity)
  rw [← abs_of_pos (show 0 < t * (2 + t) by positivity), ← abs_mul, ← hdiff,
    abs_of_pos (show 0 < t * (2 + t) by positivity)]
  exact abs_le.mpr ⟨by linarith [h₁.1], by linarith [h₂.1]⟩


variable {P : Type} [Fintype P] [DecidableEq P]

private def event (R : B → Matrix P O ℂ) (F : Matrix P P ℂ) :
    Matrix O O ℂ →ₗ[ℝ] ℝ where
  toFun X := (F * krausReport R X).trace.re
  map_add' X Y := by
    simp [krausReport, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' r X := by
    simp [krausReport, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]

private theorem event_bounds (R : B → Matrix P O ℂ) (hr : KrausTracePreserving R)
    {F : Matrix P P ℂ} (hf : IsBinaryEffect F) (Y : Matrix O O ℂ) (hy : Y.PosSemidef) :
    0 ≤ event R F Y ∧ event R F Y ≤ Y.trace.re := by
  have hp := krausReport_posSemidef R hy
  refine ⟨(Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hf.1 hp)).1, ?_⟩
  have hh := (Complex.nonneg_iff.mp (trace_mul_posSemidef_nonneg hf.2 hp)).1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, krausReport_trace R hr,
    Complex.sub_re] at hh
  exact sub_nonneg.mp hh

/-- A quantitative comparison uniform over all finite references, all
normalized inputs, all trace-preserving postprocessing and all binary effects.
Here t bounds the operator norm of the difference of the Kraus isometries. -/
theorem compare_channels (K L : A → Matrix O I ℂ)
    (hk : KrausTracePreserving K) (hl : KrausTracePreserving L)
    (t : ℝ) (ht : 0 < t) (hd : ‖differenceGram K L‖ ≤ t ^ 2)
    (d : ℕ) (X : Matrix (I × Fin d) (I × Fin d) ℂ) (hx : IsDensity X)
    (R : B → Matrix P (O × Fin d) ℂ) (hr : KrausTracePreserving R)
    (F : Matrix P P ℂ) (hf : IsBinaryEffect F) :
    |(F * krausReport R (krausReport (referenceKraus K d) X)).trace.re -
      (F * krausReport R (krausReport (referenceKraus L d) X)).trace.re| ≤ t := by
  apply twist_bound _ _ (event R F) (event_bounds R hr hf) t ht hx.1
  · rw [krausReport_trace _ (referenceKraus_complete K hk d), hx.2, Complex.one_re]
  · rw [krausReport_trace _ (referenceKraus_complete L hl d), hx.2, Complex.one_re]
  · have he : referenceKraus K d - referenceKraus L d = referenceKraus (K - L) d := by
      ext a i j
      simp only [Pi.sub_apply, referenceKraus, Matrix.sub_apply, Matrix.kronecker,
        Matrix.kroneckerMap_apply, sub_mul]
    rw [he]
    exact reference_difference_mass K L t hd d hx

omit [DecidableEq O] [DecidableEq A] in
private theorem compact_channels :
    IsCompact {K : A → Matrix O I ℂ | KrausTracePreserving K} := by
  letI : CStarAlgebra (Matrix I I ℂ) := {}
  letI : ProperSpace (A → Matrix O I ℂ) := FiniteDimensional.proper ℂ _
  apply (isCompact_closedBall (0 : A → Matrix O I ℂ) 1).of_isClosed_subset
  · exact isClosed_eq (f := fun K : A → Matrix O I ℂ => ∑ a, (K a)ᴴ * K a)
      (by fun_prop) continuous_const
  intro K hk
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro a
  have hn (b : A) : 0 ≤ (K b)ᴴ * K b :=
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _)
  have hle : (K a)ᴴ * K a ≤ 1 := by
    rw [← show ∑ b, (K b)ᴴ * K b = 1 from hk]
    exact Finset.single_le_sum (fun b _ => hn b) (Finset.mem_univ a)
  have h := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (hn a)).mpr hle
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at h
  nlinarith


variable [Fintype J] {S : J → Matrix I I ℂ}

/-- Total deficit in uncalibrated success probability across the tests. -/
def totalLoss (S : J → Matrix I I ℂ) (K : A → Matrix O I ℂ)
    (F : J → Matrix O O ℂ) : ℝ :=
  ∑ j, (1 - guessingSuccess K (projectorState (positiveProjection (S j)))
    (projectorState (negativeProjection (S j))) (F j))

/-- Exclude a whole open neighborhood of every exactly reversible channel
with these input, output and Kraus indices. -/
def Far (t : ℝ) (K : A → Matrix O I ℂ) : Prop :=
  ∀ L : A → Matrix O I ℂ, KrausTracePreserving L → FullRecoveryTarget L →
    t ^ 2 ≤ ‖differenceGram K L‖

/-- A lower bound on every far channel's loss even with all effects. -/
def Gap (S : J → Matrix I I ℂ) (O A : Type) [Fintype O] [DecidableEq O]
    [Fintype A] (t γ : ℝ) : Prop :=
  ∀ (K : A → Matrix O I ℂ) (F : J → Matrix O O ℂ),
    KrausTracePreserving K → (∀ j, IsBinaryEffect (F j)) → Far t K →
      γ ≤ totalLoss S K F

omit [Fintype J] in
private theorem positive_density (hs : Sharp S) (j : J) :
    IsDensity (projectorState (positiveProjection (S j))) :=
  ⟨projectorState_posSemidef (positiveProjection_hermitian (hs.hermitian j))
      (positiveProjection_idempotent (hs.involution j)),
   projectorState_trace (positiveProjection_hermitian (hs.hermitian j))
      (positiveProjection_idempotent (hs.involution j)) (hs.positive j)⟩

omit [Fintype J] in
private theorem negative_density (hs : Sharp S) (j : J) :
    IsDensity (projectorState (negativeProjection (S j))) :=
  ⟨projectorState_posSemidef (negativeProjection_hermitian (hs.hermitian j))
      (negativeProjection_idempotent (hs.involution j)),
   projectorState_trace (negativeProjection_hermitian (hs.hermitian j))
      (negativeProjection_idempotent (hs.involution j)) (hs.negative j)⟩

private theorem far_loss_positive [Nonempty I] (hs : Sharp S) (hm : ScalarJointCommutant S)
    (t : ℝ) (ht : 0 < t) (K : A → Matrix O I ℂ) (F : J → Matrix O O ℂ)
    (hk : KrausTracePreserving K) (hf : ∀ j, IsBinaryEffect (F j)) (hd : Far t K) :
    0 < totalLoss S K F := by
  by_contra! hn
  have hperfect : PerfectSharpDecisions K S := by
    intro j
    have hle (i : J) := (guessingSuccess_bounds K hk
      (positive_density hs i) (negative_density hs i) (hf i)).2
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun i => 1 - guessingSuccess K (projectorState (positiveProjection (S i)))
        (projectorState (negativeProjection (S i))) (F i))
      (fun i _ => sub_nonneg.mpr (hle i)) (Finset.mem_univ j)
    refine ⟨F j, (hf j).1, (hf j).2, ?_⟩
    apply (guessingSuccess_one_iff K hk (positive_density hs j) (negative_density hs j)
      (hf j)).mp
    exact le_antisymm (hle j) (sub_nonpos.mp (h.trans hn))
  have he := hd K hk ((recovery_iff hs).mpr hm K hk hperfect)
  simp [differenceGram] at he
  nlinarith


set_option maxHeartbeats 350000 in
/-- The threshold is the minimum total deficit among channels far from
every exactly reversible one. If no such channel exists, any positive
threshold suffices. This is an extremal formula, with no conditioning
constant assumed. -/
theorem positive_gap [Nonempty I] (hs : Sharp S) (hm : ScalarJointCommutant S)
    (O A : Type) [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
    (t : ℝ) (ht : 0 < t) :
    ∃ γ : ℝ, 0 < γ ∧ Gap S O A t γ ∧
      ((∀ K : A → Matrix O I ℂ, KrausTracePreserving K → ¬ Far t K) ∨
        ∃ (K : A → Matrix O I ℂ) (F : J → Matrix O O ℂ),
          KrausTracePreserving K ∧ (∀ j, IsBinaryEffect (F j)) ∧ Far t K ∧
          totalLoss S K F = γ) := by
  let C : Set (A → Matrix O I ℂ) :=
    {K | KrausTracePreserving K} ∩ {K | Far t K}
  let E : Set (J → Matrix O O ℂ) :=
    Set.univ.pi fun _ => {F | IsBinaryEffect F}
  have hc : IsCompact C := by
    apply compact_channels.inter_right
    simp only [Far, Set.setOf_forall]
    refine isClosed_iInter fun L => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    apply isClosed_le continuous_const
    unfold differenceGram
    fun_prop
  have he : IsCompact E := isCompact_univ_pi fun _ => isCompact_binaryEffects
  have hmem (F : J → Matrix O O ℂ) : F ∈ E ↔ ∀ j, IsBinaryEffect (F j) := by
    simp [E, Set.mem_pi]
  by_cases h : (C ×ˢ E).Nonempty
  · have hcont : Continuous (fun z : (A → Matrix O I ℂ) × (J → Matrix O O ℂ) =>
        totalLoss S z.1 z.2) := by
      unfold totalLoss guessingSuccess effectProbability krausReport
      fun_prop
    obtain ⟨⟨K, F⟩, ⟨⟨hk, hd⟩, hf⟩, hmin⟩ :=
      (hc.prod he).exists_isMinOn h hcont.continuousOn
    have hF := (hmem F).mp hf
    refine ⟨totalLoss S K F, far_loss_positive hs hm t ht K F hk hF hd, ?_,
      Or.inr ⟨K, F, hk, hF, hd, rfl⟩⟩
    intro L G hl hg hfar
    exact (isMinOn_iff.mp hmin) (L, G) ⟨⟨hl, hfar⟩, (hmem G).mpr hg⟩
  · have hnone : ∀ K : A → Matrix O I ℂ, KrausTracePreserving K → ¬ Far t K := by
      intro K hk hd
      apply h
      refine ⟨(K, fun _ => 0), ⟨hk, hd⟩, (hmem _).mpr ?_⟩
      intro _
      exact ⟨Matrix.PosSemidef.zero, by simpa using
        (Matrix.PosSemidef.one : (1 : Matrix O O ℂ).PosSemidef)⟩
    exact ⟨1, zero_lt_one, fun K _ hk _ hd => (hnone K hk hd).elim, Or.inl hnone⟩


/-- One trace-preserving recovery, independent of the input, the effect
and the reference dimension. The error is in binary outcome probability. -/
def RecoversWithin (K : A → Matrix O I ℂ) (t : ℝ) : Prop :=
  ∃ (n : ℕ) (R : Fin n → Matrix I O ℂ), KrausTracePreserving R ∧
    ∀ (d : ℕ) (X : Matrix (I × Fin d) (I × Fin d) ℂ), IsDensity X →
      ∀ (F : Matrix (I × Fin d) (I × Fin d) ℂ), IsBinaryEffect F →
        |(F * krausReport (referenceKraus R d)
          (krausReport (referenceKraus K d) X)).trace.re - (F * X).trace.re| ≤ t

theorem recover_of_not_far (K : A → Matrix O I ℂ) (hk : KrausTracePreserving K)
    (t : ℝ) (ht : 0 < t) (h : ¬ Far t K) : RecoversWithin K t := by
  unfold Far at h
  push Not at h
  obtain ⟨L, hl, ⟨n, R, hr, _, hfull⟩, hd⟩ := h
  refine ⟨n, R, hr, ?_⟩
  intro d X hx F hf
  have he := compare_channels K L hk hl t ht hd.le d X hx
    (referenceKraus R d) (referenceKraus_complete R hr d) F hf
  rwa [hfull] at he


/-- Each test may have its own available set, offset, signed contrast and
supremum. No attainment assumption on the available effects is required. -/
def ScoreData (K : A → Matrix O I ℂ) (S : J → Matrix I I ℂ)
    (available : J → Set (Matrix O O ℂ)) (a c s : J → ℝ) : Prop :=
  ∀ j, c j ≠ 0 ∧ IsLUB (orientedScores (available j) (a j) (c j) K
    (projectorState (positiveProjection (S j)))
    (projectorState (negativeProjection (S j)))) (s j)

/-- Any certified lower bound γ on the far-channel deficit gives an
operational recovery bound. The threshold is on the sum of score deficits
after dividing out the absolute contrast of each test. -/
theorem recover_of_gap (K : A → Matrix O I ℂ) (hk : KrausTracePreserving K)
    {t γ : ℝ} (ht : 0 < t) (hg : Gap S O A t γ)
    {available : J → Set (Matrix O O ℂ)} {a c s : J → ℝ}
    (hs : ScoreData K S available a c s)
    (hloss : ∑ j, (1 - s j / |c j|) < γ) :
    RecoversWithin K t := by
  apply recover_of_not_far K hk t ht
  intro hfar
  choose F hf hmax using fun j => exists_maximizing_effect K
    (projectorState (positiveProjection (S j)))
    (projectorState (negativeProjection (S j)))
  apply (not_lt_of_ge (hg K F hk hf hfar))
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_) hloss
  intro j _
  apply sub_le_sub_left
  apply (div_le_iff₀ (abs_pos.mpr (hs j).1)).mpr
  rw [mul_comm]
  apply (hs j).2.2
  rintro x ⟨G, _, hG, rfl⟩
  rw [orientedScore_eq]
  exact mul_le_mul_of_nonneg_left (hmax j G hG) (abs_nonneg _)

/-- For a fixed finite sharp family with scalar commutant, fixed input,
output and Kraus index sets, every positive recovery tolerance admits a
strictly positive score threshold. One recovery works for all reference
sizes and all binary effects on joint states. -/
theorem fixed_family_stability [Nonempty I] (hs : Sharp S) (hm : ScalarJointCommutant S)
    (O A : Type) [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
    (t : ℝ) (ht : 0 < t) :
    ∃ γ : ℝ, 0 < γ ∧ Gap S O A t γ ∧
      ∀ (K : A → Matrix O I ℂ), KrausTracePreserving K →
        ∀ (available : J → Set (Matrix O O ℂ)) (a c s : J → ℝ),
          ScoreData K S available a c s →
          (∑ j, (1 - s j / |c j|)) < γ → RecoversWithin K t := by
  obtain ⟨γ, hγ, hg, _⟩ := positive_gap hs hm O A t ht
  exact ⟨γ, hγ, hg, fun K hk _ _ _ _ hs' h => recover_of_gap K hk ht hg hs' h⟩


omit [Fintype O] [DecidableEq I] [DecidableEq O] [DecidableEq A] in
private theorem report_entry (K : A → Matrix O I ℂ) (X : Matrix I I ℂ)
    (o p : O) :
    krausReport K X o p =
      ∑ j, ∑ i, (∑ a, star (K a p j) * K a o i) * X i j := by
  simp only [krausReport, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [DecidableEq O] [DecidableEq A] in
/-- Factoring the Gram matrix of the coefficient columns gives a common
Kraus index set for all channels with the same input and output. -/
theorem compress (K : A → Matrix O I ℂ) (hk : KrausTracePreserving K) :
    ∃ L : O × I → Matrix O I ℂ,
      KrausTracePreserving L ∧ ∀ X, krausReport K X = krausReport L X := by
  let V : Matrix A (O × I) ℂ := fun a z => K a z.1 z.2
  classical
  have hp := Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self V)
  obtain ⟨T, ht⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp
  change Vᴴ * V = Tᴴ * T at ht
  let L : O × I → Matrix O I ℂ := fun b o i => T b (o,i)
  have he (o p : O) (i j : I) :
      ∑ a, star (K a o i) * K a p j = ∑ b, star (L b o i) * L b p j := by
    have hm := congrArg (fun M : Matrix (O × I) (O × I) ℂ => M (o,i) (p,j)) ht
    simpa only [V, L, Matrix.mul_apply, Matrix.conjTranspose_apply] using hm
  refine ⟨L, ?_, ?_⟩
  · unfold KrausTracePreserving at *
    rw [← hk]
    ext i j
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset A))]
    exact Finset.sum_congr rfl (fun o _ => (he o o i j).symm)
  · intro X
    ext o p
    simp only [report_entry, he]

private theorem reference_congr (K : A → Matrix O I ℂ) (L : B → Matrix O I ℂ)
    (he : ∀ X, krausReport K X = krausReport L X) (d : ℕ)
    (X : Matrix (I × Fin d) (I × Fin d) ℂ) :
    krausReport (referenceKraus K d) X = krausReport (referenceKraus L d) X := by
  ext ⟨o,r⟩ ⟨p,s⟩
  have h := (reference_slice K d X r s).trans ((he _).trans (reference_slice L d X r s).symm)
  exact congrArg (fun M : Matrix O O ℂ => M o p) h


/-- Recovery is stable in fixed input and output dimensions for a fixed
finite family. The threshold is independent of the Kraus count, the
available measurements, the scoring conventions and the reference size. -/
theorem fixed_dimension_stability [Nonempty I] (hs : Sharp S) (hm : ScalarJointCommutant S)
    (O : Type) [Fintype O] [DecidableEq O] (t : ℝ) (ht : 0 < t) :
    ∃ γ : ℝ, 0 < γ ∧ Gap S O (O × I) t γ ∧
      ∀ {A : Type} [Fintype A] (K : A → Matrix O I ℂ), KrausTracePreserving K →
        ∀ (available : J → Set (Matrix O O ℂ)) (a c s : J → ℝ),
          ScoreData K S available a c s →
          (∑ j, (1 - s j / |c j|)) < γ → RecoversWithin K t := by
  obtain ⟨γ, hγ, hg, hstable⟩ := fixed_family_stability hs hm O (O × I) t ht
  refine ⟨γ, hγ, hg, ?_⟩
  intro A' fa K hk available a c s hdata hloss
  classical
  obtain ⟨L, hL, he⟩ := compress K hk
  have hdata' : ScoreData L S available a c s := by
    simpa only [ScoreData, orientedScores, orientedScore, calibratedScore, guessingSuccess,
      effectProbability, he] using hdata
  obtain ⟨n, R, hr, hR⟩ := hstable L hL available a c s hdata' hloss
  refine ⟨n, R, hr, ?_⟩
  intro d X hx F hf
  rw [reference_congr K L he d X]
  exact hR d X hx F hf

end

end RecognitionPhysics.Derivation.Quantum.SharpStability
