import RecognitionPhysics.Derivation.Quantum.QubitMinimax

/-!
# Attainment for a fixed finite channel

One decoder and one purification attain a saddle. This does not require
an interchange of unrestricted optimizations over all finite channels.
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

theorem works_mono [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ} {s t : ℝ}
    (hs : Works K s) (h : s ≤ t) : Works K t := by
  obtain ⟨B,fb,db,R,hR⟩ := hs
  exact ⟨B,fb,db,R,hR.1,fun d X hx F hf => (hR.2 d X hx F hf).trans h⟩

theorem test_iff [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ}
    (hk : KrausTracePreserving K) (t : ℝ) :
    Works K t ↔ Real.sqrt (1-t) • (1 : Q) ∈ body K := by
  rw [← gram_iff hk (Real.sqrt_nonneg _)]
  rcases le_total t 1 with h|h
  · rw [Real.sq_sqrt (sub_nonneg.mpr h),sub_sub_cancel]
  rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr h), sq, mul_zero, sub_zero]
  refine ⟨fun _ => ?_,fun ht => works_mono ht h⟩
  simpa only [sq, mul_zero, sub_zero] using (gram_iff hk (le_refl 0)).mpr
    (by rw [zero_smul];exact zero_mem K)

theorem closed_works [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ}
    (hk : KrausTracePreserving K) : IsClosed {t | Works K t} := by
  simp_rw [test_iff hk]
  exact (body_compact K).isClosed.preimage
    (show Continuous (fun t : ℝ => Real.sqrt (1-t) • (1 : Q)) by fun_prop)

def cost [DecidableEq A] (K : A → Matrix O (Fin 2) ℂ) := sInf {t | Works K t}

theorem works_nonneg [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ} {t : ℝ}
    (h : Works K t) : 0 ≤ t := by
  obtain ⟨B,fb,db,R,hR⟩ := h
  obtain ⟨hd,hf,_⟩ := probe_pure (single 0 0 1)
    (by simp [trace,Matrix.single,Matrix.mul_apply,Fin.sum_univ_two])
  exact (abs_nonneg _).trans (hR.2 2 _ hd _ hf)

theorem least_cost [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ}
    (hk : KrausTracePreserving K) : IsLeast {t | Works K t} (cost K) ∧ cost K ≤ 1 := by
  have hu : (1 : ℝ) ∈ {t | Works K t} := (test_iff hk _).mpr (by
    simp only [sub_self,Real.sqrt_zero,zero_smul]
    exact zero_mem K)
  have hb : BddBelow {t | Works K t} := ⟨0,fun _ h => works_nonneg h⟩
  exact ⟨⟨(closed_works hk).csInf_mem ⟨1,hu⟩ hb,fun _ h => csInf_le hb h⟩,csInf_le hb hu⟩

theorem density_compact : IsCompact {T : Q | IsDensity T} := by
  let S := {Y : Q | (Yᴴ*Y).trace = 1}
  have hs : IsClosed S := isClosed_eq (f := fun Y : Q => (Yᴴ*Y).trace)
    (by fun_prop) continuous_const
  have hb : IsCompact {Y : Q | ∀ b j, Y b j ∈ Metric.closedBall (0 : ℂ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_closedBall _ _))
  have hc := hb.of_isClosed_subset hs (by
    intro Y hY i j
    have he : (Yᴴ*Y).trace.re = 1 := congrArg Complex.re hY
    simp only [trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum] at he
    have hp (w : ℂ) : (star w * w).re = ‖w‖^2 := by
      rw [Complex.sq_norm,← Complex.ofReal_re (Complex.normSq w),
        Complex.normSq_eq_conj_mul_self,Complex.star_def]
    simp_rw [hp] at he
    have hm : ‖Y i j‖^2 ≤ 1 := by
      rw [← he]
      exact (Finset.single_le_sum (f := fun k => ‖Y k j‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun l => ∑ k, ‖Y k l‖^2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith only [hm])
  have he : {T : Q | IsDensity T} = (fun Y : Q => Yᴴ*Y) '' S := by
    ext T
    constructor
    · rintro ⟨hp,ht⟩
      obtain ⟨Y,rfl⟩ : ∃ Y : Q, T = Yᴴ*Y :=
        CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (Matrix.nonneg_iff_posSemidef.mpr hp)
      exact ⟨Y,ht,rfl⟩
    · rintro ⟨Y,hY,rfl⟩
      exact ⟨posSemidef_conjTranspose_mul_self _,hY⟩
  rw [he]
  exact hc.image (by fun_prop)

theorem closed_all {ι : Sort*} {X : Type*} [TopologicalSpace X] {p : ι → X → Prop}
    (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter h

def Obstruction (K : A → Matrix O (Fin 2) ℂ) (t : ℝ) : Prop :=
  ∃ T : Q, IsDensity T ∧ ∀ {B : Type} [Fintype B] (R : B → Matrix (Fin 2) O ℂ),
    KrausTracePreserving R → fidelity K R T ≤ 1-t

theorem obstruction_closed (K : A → Matrix O (Fin 2) ℂ) :
    IsClosed {t | Obstruction K t} := by
  let S := {T : Q | IsDensity T}
  letI : CompactSpace S := isCompact_iff_compactSpace.mp density_compact
  let E := {p : ℝ × S | ∀ (B : Type) (_ : Fintype B) (R : B → Matrix (Fin 2) O ℂ),
    KrausTracePreserving R → fidelity K R p.2.val ≤ 1-p.1}
  have hc : IsClosed E := by
    refine closed_all (fun B => closed_all (fun fb => closed_all (fun R => closed_all (fun _ => ?_))))
    apply isClosed_le
    · unfold fidelity size
      fun_prop
    · fun_prop
  have he : {t | Obstruction K t} = Prod.fst '' E := by
    ext t
    constructor
    · rintro ⟨T,ht,h⟩
      exact ⟨(t,⟨T,ht⟩),@h,rfl⟩
    · rintro ⟨⟨t,T⟩,h,rfl⟩
      exact ⟨T.val,T.property,fun R hr => h _ _ R hr⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace E hc

theorem saddle [DecidableEq A] {K : A → Matrix O (Fin 2) ℂ}
    (hk : KrausTracePreserving K) :
    (∃ R : Slots A O → Matrix (Fin 2) O ℂ, Recovers K R (cost K)) ∧ Obstruction K (cost K) := by
  obtain ⟨hl,hu⟩ := least_cost hk
  constructor
  · obtain ⟨R,h⟩ := recover_body hk ((test_iff hk (cost K)).mp hl.1)
    rw [Real.sq_sqrt (sub_nonneg.mpr hu),sub_sub_cancel] at h
    exact ⟨R,h⟩
  have hs : Set.Iio (cost K) ⊆ {t | Obstruction K t} := by
    intro t ht
    have h : ¬Works K t := fun h => (show t < cost K from ht).not_ge (hl.2 h)
    obtain ⟨T,hT,hR⟩ := failure (Real.sqrt_nonneg _) (mt (test_iff hk t).mpr h)
    rw [Real.sq_sqrt (sub_nonneg.mpr (le_trans (le_of_lt ht) hu))] at hR
    exact ⟨T,hT,fun R hr => (hR R hr).le⟩
  have hh := closure_minimal hs (obstruction_closed K)
  rw [closure_Iio] at hh
  exact hh (Set.mem_Iic.mpr le_rfl)

end
end RecognitionPhysics.Derivation.Quantum.QubitPointwise.Minimax
