import RecognitionPhysics.Derivation.Quantum.QubitSaddle

/-!
# Exact extremal formulation of the public error envelope

At a fixed signal it suffices to quantify over channels and a pair
of binary effects achieving at least that signal. There is no reference,
decoder or effect maximization left in the Gram test. Output dimension
and channel Kraus count can be any finite sizes.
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

def admissible (q : ℝ) (K : A → Matrix O (Fin 2) ℂ) : Prop :=
  KrausTracePreserving K ∧ ∃ F, (∀ j, IsBinaryEffect (F j)) ∧ q ≤ signal K F

theorem signal_bound (K : A → Matrix O (Fin 2) ℂ)
    {F G : Bool → Matrix O O ℂ} (hF : Maxima K F) (hG : ∀ j, IsBinaryEffect (G j)) :
    signal K G ≤ signal K F :=
  sub_le_sub (add_le_add ((hF true).2 _ (hG true)) ((hF false).2 _ (hG false))) le_rfl

def costs (q : ℝ) : Set ℝ := {u |
  ∃ (A O : Type) (_ : Fintype A) (_ : Fintype O) (_ : DecidableEq A) (_ : DecidableEq O)
    (K : A → Matrix O (Fin 2) ℂ), admissible q K ∧ cost K = u}

theorem budget_costs (D t : ℝ) :
    Budget D t ↔ t ∈ upperBounds (costs |1-D|) := by
  constructor
  · intro h u hu
    obtain ⟨A,O,fa,fo,da,dO,K,⟨hk,G,hG,hs⟩,rfl⟩ := hu
    obtain ⟨F,hF⟩ := maxima_exist K
    have hv := hs.trans (signal_bound K hF hG)
    obtain ⟨V,a,c,s,hd,he⟩ := (attainable_iff hk hF D).mpr hv
    obtain ⟨B,fb,db,R,_,hr⟩ := h K hk
    exact (least_cost hk).1.2 ⟨B,fb,db,R,hr V a c s hd he⟩
  intro h A O fa fo da dO K hk
  obtain ⟨R,hR⟩ := (saddle hk).1
  refine ⟨_,inferInstance,inferInstance,R,hR.1,?_⟩
  intro available a c s hd he
  obtain ⟨F,hF⟩ := maxima_exist K
  have hs : |1-D| ≤ signal K F := by rw [← he]; exact restricted_signal hk hF hd
  have hc : cost K ≤ t := h ⟨A,O,fa,fo,da,dO,K,⟨hk,F,fun j => (hF j).1,hs⟩,rfl⟩
  exact ⟨hR.1,fun d X hx E he => (hR.2 d X hx E he).trans hc⟩

/-- The infimum in the original definition is attained for every attainable deficit. -/
theorem optimum_least {D : ℝ} (hd : |1-D| ≤ 1) :
    IsLeast {t | Budget D t} (optimum D) := by
  have hl : BddBelow {t | Budget D t} := ⟨envelope D,fun _ h => lower_bound hd h⟩
  refine ⟨(budget_costs _ _).mpr ?_,fun _ h => csInf_le hl h⟩
  intro u hu
  exact le_csInf (s := {t | Budget D t}) ⟨curve D,@pointwise_upper D⟩
    (fun t h => (budget_costs _ _).mp h hu)

/-- No assertion of a maximizing channel across unbounded finite dimensions. -/
theorem optimum_lub {D : ℝ} (hd : |1-D| ≤ 1) :
    IsLUB (costs |1-D|) (optimum D) :=
  ⟨(budget_costs _ _).mp (optimum_least hd).1,fun _ h =>
    (optimum_least hd).2 ((budget_costs _ _).mpr h)⟩

theorem optimum_iff {D t : ℝ} (hd : |1-D| ≤ 1) :
    optimum D ≤ t ↔ Budget D t := by
  refine ⟨fun h => (budget_costs _ _).mpr ?_,fun h => (optimum_least hd).2 h⟩
  exact fun _ hu => ((optimum_lub hd).1 hu).trans h

/-- Only the two measured effects, the original channel and a positive
    Gram matrix occur in the extremal problem. -/
def GramBound (q t : ℝ) : Prop :=
  ∀ {A O : Type} [Fintype A] [Fintype O] [DecidableEq A] [DecidableEq O]
    (K : A → Matrix O (Fin 2) ℂ), admissible q K →
    ∃ M : Frame A O, M ∈ feasible A O ∧ cross K M = Real.sqrt (1-t) • (1 : Q)

theorem budget_gram (D t : ℝ) : Budget D t ↔ GramBound |1-D| t := by
  rw [budget_costs]
  constructor
  · intro h A O fa fo da dO K ha
    have hu : cost K ≤ t := h ⟨A,O,fa,fo,da,dO,K,ha,rfl⟩
    exact (test_iff ha.1 t).mp (works_mono (least_cost ha.1).1.1 hu)
  intro h u hu
  obtain ⟨A,O,fa,fo,da,dO,K,ha,rfl⟩ := hu
  exact (least_cost ha.1).1.2 ((test_iff ha.1 t).mpr (h K ha))

theorem sharp_gram {D t : ℝ} (hd : |1-D| ≤ 1) :
    optimum D ≤ t ↔ GramBound |1-D| t :=
  (optimum_iff hd).trans (budget_gram D t)

/-- Every strictly smaller number fails already for a single density of
    one channel. The density is chosen before any decoder. -/
theorem witness_below {D t : ℝ} (hd : |1-D| ≤ 1) (ht : t < optimum D) :
    ∃ (A O : Type) (_ : Fintype A) (_ : Fintype O) (_ : DecidableEq A) (_ : DecidableEq O)
      (K : A → Matrix O (Fin 2) ℂ), admissible |1-D| K ∧
      ∃ T : Q, IsDensity T ∧ ∀ {B : Type} [Fintype B] (R : B → Matrix (Fin 2) O ℂ),
        KrausTracePreserving R → fidelity K R T < 1-t := by
  obtain ⟨u,hu,ht'⟩ : ∃ u ∈ costs |1-D|, t < u := by
    by_contra! hn
    exact ht.not_ge ((optimum_lub hd).2 hn)
  obtain ⟨A,O,fa,fo,da,dO,K,ha,rfl⟩ := hu
  obtain ⟨T,hT,h⟩ := (saddle ha.1).2
  exact ⟨A,O,fa,fo,da,dO,K,ha,T,hT,fun R hr =>
    (h R hr).trans_lt (sub_lt_sub_left ht' 1)⟩

/-- The same least feasible value for restricted and full access. -/
theorem exact_reduction {q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    IsLeast {t | GramBound q t} (fullOptimum (1-q)) := by
  have he : |1-(1-q)| = q := by rw [sub_sub_cancel,abs_of_nonneg hq]
  have hd : |1-(1-q)| ≤ 1 := he.le.trans hu
  have hv := optimum_eq (1-q)
  rw [he] at hv
  rw [← hv]
  have h (t : ℝ) : optimum (1-q) ≤ t ↔ GramBound q t := by
    have h := sharp_gram (t := t) hd
    rw [he] at h
    exact h
  exact ⟨(h _).mp le_rfl,fun t ht => (h t).mpr ht⟩

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax
