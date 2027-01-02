import RecognitionPhysics.Derivation.Quantum.QubitTwelve

/-!
# The exact global optimum is attained at bounded dimension

The six-block condition is closed jointly in signal and error. A single
fixed-size real polynomial system with one universal decoder tuple
therefore describes the complete hypograph, including its boundary.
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

theorem blocks_compact :
    IsCompact {L : Branches | (∑ i, budget (L i)) = 1} := by
  let f (K : Label × Four → Q) : Branches := fun i a => K (i,a)
  have he : {L : Branches | (∑ i, budget (L i)) = 1} =
      f '' {K : Label × Four → Q | KrausTracePreserving K} := by
    ext L
    constructor
    · intro h
      refine ⟨fun p => L p.1 p.2,?_,rfl⟩
      change KrausTracePreserving (fun p : Label × Four => L p.1 p.2)
      unfold KrausTracePreserving
      rw [Fintype.sum_prod_type]
      exact h
    · rintro ⟨K,hK,rfl⟩
      change KrausTracePreserving K at hK
      unfold KrausTracePreserving at hK
      rw [Fintype.sum_prod_type] at hK
      exact hK
  rw [he]
  exact (tp_compact _).image (by unfold f;fun_prop)

theorem readout_compact : IsCompact {F : Readout | ∀ i j, IsBinaryEffect (F i j)} :=
  isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_binaryEffects

def totalScore (L : Branches) (F : Readout) := ∑ i, score (L i) (F i)

def totalFidelity (L R : Branches) (T : Q) := ∑ i, fidelity (L i) (R i) T

theorem continuous_scores {I : Type} [TopologicalSpace I] {f : I → Branches}
    {g : I → Readout} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => totalScore (f i) (g i)) := by
  unfold totalScore score krausReport
  fun_prop

theorem continuous_fidelities {I : Type} [TopologicalSpace I] {f : I → Branches}
    {g : I → Q} (R : Branches) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun i => totalFidelity (f i) R (g i)) := by
  unfold totalFidelity fidelity size compose
  fun_prop

theorem test_closed : IsClosed {u : ℝ × ℝ | test u.1 u.2} := by
  let X := {L : Branches | (∑ i, budget (L i)) = 1}
  let Y := {F : Readout | ∀ i j, IsBinaryEffect (F i j)}
  let Z := {T : Q | IsDensity T}
  letI : CompactSpace X := isCompact_iff_compactSpace.mp blocks_compact
  letI : CompactSpace Y := isCompact_iff_compactSpace.mp readout_compact
  letI : CompactSpace Z := isCompact_iff_compactSpace.mp density_compact
  let E := {p : (ℝ × ℝ) × X × Y × Z |
    p.1.1 ≤ totalScore p.2.1.val p.2.2.1.val ∧
    ∀ R : Branches, (∀ i, KrausTracePreserving (R i)) →
      totalFidelity p.2.1.val R p.2.2.2.val ≤ 1 - p.1.2}
  have hx : Continuous (fun p : (ℝ × ℝ) × X × Y × Z => p.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hy : Continuous (fun p : (ℝ × ℝ) × X × Y × Z => p.2.2.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have hz : Continuous (fun p : (ℝ × ℝ) × X × Y × Z => p.2.2.2.val) :=
    continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hc : IsClosed E := by
    apply IsClosed.inter
    · have h1 : Continuous (fun p : (ℝ × ℝ) × X × Y × Z =>
          totalScore p.2.1.val p.2.2.1.val) := continuous_scores hx hy
      exact isClosed_le (f := fun p => p.1.1) (by fun_prop) h1
    · refine closed_all (fun R => closed_all (fun _ => ?_))
      apply isClosed_le
      · exact continuous_fidelities R hx hz
      · fun_prop
  have he : {u : ℝ × ℝ | test u.1 u.2} = Prod.fst '' E := by
    ext u
    constructor
    · rintro ⟨L,F,T,hL,hF,hq,hT,hu⟩
      exact ⟨(u,⟨L,hL⟩,⟨F,hF⟩,⟨T,hT⟩),⟨hq,hu⟩,rfl⟩
    · rintro ⟨⟨v,L,F,T⟩,⟨hq,hu⟩,rfl⟩
      exact ⟨L.val,F.val,T.val,L.property,F.property,hq,T.property,hu⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace E hc

theorem test_down {q t u : ℝ} (ht : test q t) (hu : u ≤ t) : test q u := by
  obtain ⟨L,F,T,hL,hF,hq,hT,h⟩ := ht
  exact ⟨L,F,T,hL,hF,hq,hT,fun R hr => (h R hr).trans (sub_le_sub_left hu 1)⟩

theorem test_iff_optimum {D t : ℝ} (hd : |1-D| ≤ 1) :
    test |1-D| t ↔ t ≤ optimum D := by
  constructor
  · rintro ⟨L,F,T,h⟩
    obtain ⟨ha,hc⟩ := realize h
    exact hc.trans ((optimum_lub hd).1
      ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,direct L,ha,rfl⟩)
  · have hh : Set.Iio (optimum D) ⊆ {u | test |1-D| u} := by
      intro u hu
      obtain ⟨v,hv,h⟩ : ∃ v ∈ costs |1-D|, u < v := by
        by_contra! hn
        exact (show u < optimum D from hu).not_ge ((optimum_lub hd).2 hn)
      obtain ⟨A,O,fa,fo,da,dO,K,hk,rfl⟩ := hv
      exact test_down (test_of_channel hk) h.le
    have hc : IsClosed {u | test |1-D| u} :=
      test_closed.preimage (f := fun u => (|1-D|,u)) (by fun_prop)
    have h := closure_minimal hh hc
    rw [closure_Iio] at h
    exact fun ht => h ht

theorem test_iff_full {q t : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    test q t ↔ t ≤ fullOptimum (1-q) := by
  have he : |1-(1-q)| = q := by rw [sub_sub_cancel,abs_of_nonneg hq]
  simpa only [optimum_eq,he] using
    test_iff_optimum (t := t) (D := 1-q) (he.le.trans hu)

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.FullRange
