import RecognitionPhysics.Derivation.Quantum.SharpSectorOptimal

/-! # Equivalent selector and Gram assumptions -/

namespace RecognitionPhysics.Derivation.Quantum.SectorRecovery

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.SupremumDecisionRecovery
open SharpCoherence ErasedDecision SharpDephasing SharpUpdate SharpRate UnitaryStep Matrix
open scoped Kronecker ComplexOrder MatrixOrder

noncomputable section

variable {I O A B C : Type} [Fintype I] [Fintype O] [Fintype A] [Fintype B] [Fintype C]


variable [DecidableEq I] [DecidableEq O] [DecidableEq A]
  {P : Matrix I I ℂ} {K : A → Matrix O I ℂ} {u v : I → ℂ}

/-- The two sharp maps can be obtained by complete finite selectors
    precisely under the two-sector Gram condition and trace preservation. -/
theorem gram_iff (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1) :
    KrausTracePreserving K ∧ SectorGram P K ↔
      ∃ n : ℕ, ∃ E F : Fin n → Matrix I O ℂ, Branches P K E F := by
  constructor
  · rintro ⟨ht,hk⟩
    obtain ⟨u,v,h⟩ := pair_exists hp hn ho
    have hg : IsBinaryEffect (0 : Matrix O O ℂ) := ⟨PosSemidef.zero,by
      simpa using (Matrix.PosSemidef.one : (1 : Matrix O O ℂ).PosSemidef)⟩
    obtain ⟨_,_,_,_,n,D,hd⟩ := extract hP hp hn h ht hk hg
    exact ⟨n,_,_,hd.split hP hp⟩
  · rintro ⟨_,_,_,h⟩
    exact ⟨branches_tp hp h,branches_gram hP hp hn ho h⟩

/-- Any choice of a unit vector from each sector works. The maximizing
    effect and decoder are allowed to depend on the channel. -/
theorem any_pair (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Pair P u v) {E : B → Matrix I O ℂ} {F : C → Matrix I O ℂ}
    (hb : Branches P K E F) :
    ∃ s : ℝ, IsGreatest (successes K (halfOuter (u+v)) (halfOuter (u-v))) s ∧
      IsLeast (rates K) (1-s) ∧
      (∃ n : ℕ, ∃ D : Fin n → Matrix I O ℂ, Decodes P K D (2*s-1) ∧ Recovers K D (1-s)) ∧
      (FullRecoveryTarget K ↔ s = 1) := by
  obtain ⟨s,hs⟩ := best_score K (halfOuter (u+v)) (halfOuter (u-v))
  exact ⟨s,hs,optimal hP hp hn h (branches_tp hp hb) (branches_gram hP hp hn ho hb) hs⟩

/-- Choose the input pair before choosing any output space, channel or
    selector families. The all-reference error is one minus the score. -/
theorem one_pair (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1) :
    ∃ X Y : Matrix I I ℂ, Pure X ∧ Pure Y ∧ X * Y = 0 ∧
      ∀ {O A B C : Type} [Fintype O] [Fintype A] [Fintype B] [Fintype C]
        [DecidableEq O] [DecidableEq A]
        {K : A → Matrix O I ℂ} {E : B → Matrix I O ℂ} {F : C → Matrix I O ℂ},
        Branches P K E F →
          ∃ s : ℝ, IsGreatest (successes K X Y) s ∧ IsLeast (rates K) (1-s) ∧
            (FullRecoveryTarget K ↔ s = 1) := by
  obtain ⟨u,v,h⟩ := pair_exists hp hn ho
  obtain ⟨hx,hy,hxy⟩ := h.pure hP
  refine ⟨_,_,hx,hy,hxy,?_⟩
  intro O A B C fo fa fb fc do' da K E F hb
  obtain ⟨s,hs,hl,_,hr⟩ := any_pair hP hp hn ho h hb
  exact ⟨s,hs,hl,hr⟩


/-- A score for an available effect already gives an error bound.
    Optimality over all effects is needed to conclude equality. -/
theorem score_bound (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Pair P u v) {E : B → Matrix I O ℂ} {F : C → Matrix I O ℂ}
    (hb : Branches P K E F) :
    ∃ n : ℕ, ∃ D : Fin n → Matrix I O ℂ, ∀ G : Matrix O O ℂ, IsBinaryEffect G →
      Recovers K D (1-guessingSuccess K (halfOuter (u+v)) (halfOuter (u-v)) G) := by
  obtain ⟨s,hs,_,⟨n,D,_,hd⟩,_⟩ := any_pair hP hp hn ho h hb
  refine ⟨n,D,?_⟩
  intro G hg
  refine ⟨hd.1,?_⟩
  intro d X hx W hw
  exact (hd.2 d X hx W hw).trans (sub_le_sub_left (hs.2 ⟨G,hg,rfl⟩) 1)

theorem square (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1)
    (h : Pair P u v) {K : A → Matrix I I ℂ} {E : B → Matrix I I ℂ} {F : C → Matrix I I ℂ}
    (hb : Branches P K E F) :
    ∃ s : ℝ, IsGreatest (successes K (halfOuter (u+v)) (halfOuter (u-v))) s ∧
      IsLeast (rates K) (1-s) ∧ ((∃ H W, Interpolation K H W) ↔ s = 1) := by
  obtain ⟨s,hs,hl,_,hr⟩ := any_pair hP hp hn ho h hb
  refine ⟨s,hs,hl,?_⟩
  constructor
  · rintro ⟨_,_,hw⟩
    exact hr.mp hw.2.1.recovers
  · intro he
    letI := SharpCoherence.inhabited hn
    obtain ⟨_,hu⟩ := square_unitary K (branches_tp hp hb) (hr.mpr he)
    exact hu.interpolation


/-- Two copies have finite sharp selectors for every nontrivial projection
    but cannot realize these two laws with one matrix per selector. -/
theorem two_copies (hP : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) (ho : P ≠ 1) :
    FullRecoveryTarget (twoCopies I) ∧
      (∃ n : ℕ, ∃ E F : Fin n → Matrix I (I × Bool) ℂ, Branches P (twoCopies I) E F) ∧
      ¬ ∃ E F : Matrix I (I × Bool) ℂ, Realizes P (twoCopies I) E F := by
  letI := SharpCoherence.inhabited hn
  have hempty : SharpCriterion.Sharp (fun _ : Empty => (0 : Matrix I I ℂ)) := by
    constructor <;> intro j <;> cases j
  obtain ⟨ht,hr,_,hx⟩ := doubled_boundary hempty
  refine ⟨hr,(gram_iff hP hp hn ho).mp ⟨ht,?_⟩,?_⟩
  · intro i j
    let c := if i = j then (2 : ℂ)⁻¹ else 0
    refine ⟨c,c,?_⟩
    rw [twoCopies_gram,← smul_add,add_sub_cancel]
  · rintro ⟨E,F,h⟩
    obtain ⟨r,hf⟩ := classify hP hp hn ho h
    have he := (recovery_iff hP hp hn ho hf).mp hr
    obtain ⟨_,_,V,hv,hh⟩ := hf
    exact hx ⟨V,hv,fun X => by simp [hh,he,reduced]⟩

/-- Without the sharp-branch premise, any orthogonal pure pair can be
    perfectly distinguished despite optimal recovery error one half. -/
theorem unrestricted {X Y : Matrix I I ℂ} (hx : Pure X) (hy : Pure Y) (hxy : X * Y = 0) :
    KrausTracePreserving (dephase X) ∧ IsGreatest (successes (dephase X) X Y) 1 ∧
      IsLeast (rates (dephase X)) (1/2) := by
  have hX := hx.positive.isHermitian
  have hY := hy.positive.isHermitian
  have ht := dephase_preserving hX hx.projection
  have hn : X ≠ 0 := by
    intro h
    simpa [h] using hx.trace_one
  have ho : X ≠ 1 := by
    intro h
    rw [h,Matrix.one_mul] at hxy
    simpa [hxy] using hy.trace_one
  have hyx : Y * X = 0 := by
    simpa only [conjTranspose_mul,hX.eq,hY.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose hxy
  have hd : Form X (dephase X) 0 := ⟨le_rfl,zero_le_one,1,by simp,fun Z => by
    simp [reduced]⟩
  refine ⟨ht,⟨?_,?_⟩,by simpa using least_error hX hx.projection hn ho hd⟩
  · obtain ⟨hp,hq,hu,hv⟩ := best_decision hx hxy
    refine ⟨X,⟨hp,hq⟩,?_⟩
    rw [guessingSuccess,effectProbability_complement _ ht hy.trace_one,
      effectProbability,effectProbability,dephase_fixes hX hx.projection (M := X) rfl,
      dephase_fixes hX hx.projection (hxy.trans hyx.symm),hu,hv]
    norm_num
  · rintro _ ⟨G,hg,rfl⟩
    exact (guessingSuccess_bounds _ ht ⟨hx.positive,hx.trace_one⟩
      ⟨hy.positive,hy.trace_one⟩ hg).2

end
end RecognitionPhysics.Derivation.Quantum.SectorRecovery
