import RecognitionPhysics.Derivation.Quantum.UnitaryStep
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Identifying the time generator of a finite channel

Fixed binary tests of the predicted positive projections at times
one and an irrational number determine the conjugation group of a
Hermitian generator whenever the family has scalar joint commutant.
A common trace reference fixes the undetectable scalar offset.
On bounded sets the identification is uniformly stable. Without a
bound, no finite list of times ensures stability.
-/

namespace RecognitionPhysics.Derivation.Quantum.Generator

open Matrix UnitaryStep SharpCriterion
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {I A J : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {K L : A → Matrix I I ℂ} {H G : Matrix I I ℂ} {W V : ℝ → Matrix I I ℂ}

def action (W : ℝ → Matrix I I ℂ) (t : ℝ) (X : Matrix I I ℂ) :=
  W t * X * (W t)ᴴ

def SameAt (W V : ℝ → Matrix I I ℂ) (t : ℝ) : Prop :=
  ∀ X, action W t X = action V t X

theorem action_zero (h : Interpolation K H W) (X) : action W 0 X = X := by
  simp [action,h.2.2.2.1]

theorem action_add (h : Interpolation K H W) (s t : ℝ) (X) :
    action W (s+t) X = action W s (action W t X) := by
  simp only [action,h.2.2.2.2.1,conjTranspose_mul,Matrix.mul_assoc]

theorem action_one (h : Interpolation K H W) (X) :
    action W 1 X = krausReport K X := (h.2.1.2.2.1 X).symm

theorem inverse_time (h : Interpolation K H W) (t : ℝ) :
    W (-t) = (W t)ᴴ := by
  have hu := h.2.2.2.2.2.1 t
  calc
    _ = W (-t) * (W t * (W t)ᴴ) := by rw [Matrix.mul_eq_one_comm.mp hu,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,← h.2.2.2.2.1,neg_add_cancel,h.2.2.2.1,one_mul]

theorem inverse_action (h : Interpolation K H W) (t : ℝ) (X) :
    action W (-t) (action W t X) = X := by
  rw [← action_add h,neg_add_cancel,action_zero h]

def agreement (h : Interpolation K H W) (k : Interpolation L G V) : AddSubgroup ℝ where
  carrier := {t | SameAt W V t}
  zero_mem' := fun X => by rw [action_zero h,action_zero k]
  add_mem' := by
    intro s t hs ht X
    rw [action_add h, action_add k, ht X, hs]
  neg_mem' := by
    intro t ht X
    have hx : action W t (action V (-t) X) = X := by
      rw [ht,← action_add k,add_neg_cancel,action_zero k]
    exact (congrArg (action W (-t)) hx).symm.trans (inverse_action h _ _)

theorem continuous_action (h : Interpolation K H W) (X) :
    Continuous (fun t => action W t X) := by
  have hc := h.2.2.2.2.2.2.1
  simp only [action,← inverse_time h]
  exact (hc.mul continuous_const).mul (hc.comp continuous_neg)

/-- Equality at two times with irrational ratio propagates to the
whole group by density and continuity. -/
theorem two_times (h : Interpolation K H W) (k : Interpolation L G V)
    {θ : ℝ} (hi : Irrational θ) (h1 : SameAt W V 1) (e : SameAt W V θ) : ∀ t, SameAt W V t := by
  have hd : Dense (AddSubgroup.closure {θ, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hi)
  have incl : AddSubgroup.closure {θ, (1 : ℝ)} ≤ agreement h k := by
    rw [AddSubgroup.closure_le, Set.pair_subset_iff]
    exact ⟨e,h1⟩
  intro t X
  have he : Set.EqOn (fun t => action W t X) (fun t => action V t X)
      (AddSubgroup.closure {θ, (1 : ℝ)} : Set ℝ) := fun _ ht => incl ht X
  exact he.closure (continuous_action h X) (continuous_action k X) (hd t)

theorem agreement_all (h : Interpolation K H W) (k : Interpolation K G V)
    {θ : ℝ} (hi : Irrational θ) (e : SameAt W V θ) : ∀ t, SameAt W V t :=
  two_times h k hi (fun X => by rw [action_one h,action_one k]) e

theorem action_derivative (h : Interpolation K H W) (X : Matrix I I ℂ) :
    HasDerivAt (fun t => action W t X)
      (Complex.I • (H * X - X * H)) (0 : ℝ) := by
  have hd := h.2.2.2.2.2.2.2
  have hx := ((hd 0).mul_const X).mul ((hd (0 - 0)).comp_const_sub (0 : ℝ) 0)
  simp only [action,← inverse_time h]
  simpa only [zero_sub,neg_zero,h.2.2.2.1,one_mul,mul_one,mul_neg,← sub_eq_add_neg,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub] using hx

def Offset (H G : Matrix I I ℂ) : Prop :=
  ∃ r : ℝ, H - G = (r : ℂ) • (1 : Matrix I I ℂ)

theorem central_scalar [Nonempty I] (C : Matrix I I ℂ)
    (h : ∀ X, C * X = X * C) : ∃ c : ℂ, C = c • (1 : Matrix I I ℂ) := by
  obtain ⟨b⟩ := ‹Nonempty I›
  refine ⟨C b b,?_⟩
  ext i j
  have he := congrArg (fun M : Matrix I I ℂ => M i b)
    (h (fun u v => if u = j then (if v = b then 1 else 0) else 0))
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite, ite_mul] using he

theorem offset_of_agreement [Nonempty I] (h : Interpolation K H W)
    (k : Interpolation L G V) (e : ∀ t, SameAt W V t) : Offset H G := by
  have comm (X) : (H-G) * X = X * (H-G) := by
    have he : (fun t => action W t X) = (fun t => action V t X) := funext fun t => e t X
    have hd := action_derivative h X
    rw [he] at hd
    have ht := smul_right_injective (Matrix I I ℂ) Complex.I_ne_zero
      (hd.unique (action_derivative k X))
    rw [Matrix.sub_mul,Matrix.mul_sub]
    rw [sub_eq_sub_iff_add_eq_add] at ht ⊢
    simpa only [add_comm] using ht
  obtain ⟨c,hc⟩ := central_scalar (H-G) comm
  have sm : (c : ℂ) = c.re := by
    obtain ⟨i⟩ := ‹Nonempty I›
    have hh : (H-G)ᴴ = H-G := by rw [conjTranspose_sub,h.1.eq,k.1.eq]
    rw [hc] at hh
    have he := congrArg (fun M : Matrix I I ℂ => M i i) hh
    have ec : star c = c := by simpa using he
    exact (Complex.conj_eq_iff_re.mp ec).symm
  exact ⟨c.re,hc.trans (by rw [← sm])⟩

theorem same_on_iff_commute (h : Interpolation K H W) (k : Interpolation L G V)
    (t : ℝ) (X : Matrix I I ℂ) :
    action W t X = action V t X ↔ (V t)ᴴ * W t * X = X * ((V t)ᴴ * W t) := by
  have u := h.2.2.2.2.2.1 t
  have v := k.2.2.2.2.2.1 t
  constructor
  · intro he
    have e := congrArg (fun M => (V t)ᴴ * M * W t) he
    change (V t)ᴴ * (W t * X * (W t)ᴴ) * W t =
      (V t)ᴴ * (V t * X * (V t)ᴴ) * W t at e
    rw [Matrix.mul_assoc, Matrix.mul_assoc _ (W t)ᴴ, u, mul_one,
      ← Matrix.mul_assoc (V t)ᴴ _ (V t)ᴴ, ← Matrix.mul_assoc (V t)ᴴ (V t), v, one_mul] at e
    simpa only [Matrix.mul_assoc] using e
  · intro he
    have vv := Matrix.mul_eq_one_comm.mp v
    have uu := Matrix.mul_eq_one_comm.mp u
    have e := congrArg (fun M => V t * M * (W t)ᴴ) he
    change V t * ((V t)ᴴ * W t * X) * (W t)ᴴ =
      V t * (X * ((V t)ᴴ * W t)) * (W t)ᴴ at e
    rw [← Matrix.mul_assoc (V t) _ X, ← Matrix.mul_assoc (V t) (V t)ᴴ, vv, one_mul,
      Matrix.mul_assoc (V t) (X * _),Matrix.mul_assoc X,Matrix.mul_assoc (V t)ᴴ,uu,mul_one] at e
    simpa only [action,Matrix.mul_assoc] using e

theorem agreement_of_offset (h : Interpolation K H W)
    (k : Interpolation L G V) (e : Offset H G) : ∀ t, SameAt W V t := by
  obtain ⟨r,hr⟩ := e
  intro t X
  apply (same_on_iff_commute h k t X).mpr
  let Z := t • (Complex.I • ((r : ℂ) • (1 : Matrix I I ℂ)))
  have hz (Y : Matrix I I ℂ) : Commute Z Y :=
    (((Commute.one_left Y).smul_left (r : ℂ)).smul_left Complex.I).smul_left t
  have split : W t = V t * NormedSpace.exp ℝ Z := by
    rw [h.2.2.1,k.2.2.1,sub_eq_iff_eq_add.mp hr,add_comm,smul_add,smul_add]
    exact NormedSpace.exp_add_of_commute (hz _).symm
  rw [split,← Matrix.mul_assoc,k.2.2.2.2.2.1,one_mul]
  exact ((hz X).exp_left ℝ).eq

theorem offset_trace [Nonempty I] (h : Offset H G) (e : H.trace = G.trace) : H = G := by
  obtain ⟨r,hr⟩ := h
  have t := congrArg Matrix.trace hr
  simp [Matrix.trace_sub,e,Matrix.trace_smul,Matrix.trace_one] at t
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hz : r = 0 := by simpa [hn] using t
  exact sub_eq_zero.mp (by simpa [hz] using hr)

open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open BornBridge

def step (W : ℝ → Matrix I I ℂ) (t : ℝ) (_ : Fin 1) := W t

theorem projection_action (h : Interpolation K H W) (t : ℝ)
    {P : Matrix I I ℂ} (ha : P.IsHermitian) (hp : P * P = P) :
    (action W t P).IsHermitian ∧ action W t P * action W t P = action W t P ∧
    (action W t P).trace = P.trace := by
  have hu := h.2.2.2.2.2.1 t
  have inv : (W t)ᴴ * (W t * P * (W t)ᴴ) = P * (W t)ᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul]
  unfold action
  refine ⟨?_,?_,?_⟩
  · simp [Matrix.IsHermitian,ha.eq,Matrix.mul_assoc]
  · rw [Matrix.mul_assoc,inv,← Matrix.mul_assoc,Matrix.mul_assoc _ P P,hp]
  · rw [Matrix.trace_mul_cycle,hu,one_mul]

theorem report_state (V : ℝ → Matrix I I ℂ) (t : ℝ) (P : Matrix I I ℂ) :
    krausReport (step V t) (projectorState P) = P.trace⁻¹ • action V t P := by
  simp [krausReport,step,projectorState,action]

/-- The reference projector is fixed by the candidate W. One probability
of the actual evolution V determines whether the projectors coincide. -/
theorem test_iff (h : Interpolation K H W) (k : Interpolation L G V)
    (t : ℝ) {P : Matrix I I ℂ} (ha : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) :
    effectProbability (step V t) (projectorState P) (action W t P) = 1 ↔
    action W t P = action V t P := by
  obtain ⟨hb,hbb,hbt⟩ := projection_action h t ha hp
  obtain ⟨hc,hcc,hct⟩ := projection_action k t ha hp
  have hz := projection_trace_ne_zero ha hp hn
  constructor
  · intro he
    have ht := effect_trace_eq_of_probability _ (projectorState_posSemidef ha hp)
      (projection_posSemidef hb hbb) he
    rw [report_state,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.ofReal_one] at ht
    replace ht := congrArg (fun z : ℂ => P.trace * z) ht
    dsimp only at ht
    rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul,mul_one] at ht
    apply sub_eq_zero.mp
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_sub,hb.eq,hc.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
      hbb,hcc,Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_sub,
      Matrix.trace_mul_comm (action V t P),ht,hbt,hct]
    ring
  · intro he
    rw [effectProbability,report_state,← he,Matrix.mul_smul,hbb,Matrix.trace_smul,
      smul_eq_mul,hbt,inv_mul_cancel₀ hz,Complex.one_re]

variable {S : J → Matrix I I ℂ}

/-- At time t measure each transported positive projection predicted
by W on the evolution V of its normalized positive subspace. The
effect is fixed in advance, and cannot be refitted to V. -/
def TestsAgree (S : J → Matrix I I ℂ) (W V : ℝ → Matrix I I ℂ) (t : ℝ) : Prop :=
  ∀ j, effectProbability (step V t) (projectorState (positiveProjection (S j)))
    (action W t (positiveProjection (S j))) = 1

theorem tests_of_same (h : Interpolation K H W) (k : Interpolation L G V)
    (hs : Sharp S) {t : ℝ} (e : SameAt W V t) : TestsAgree S W V t := by
  intro j
  exact (test_iff h k t (positiveProjection_hermitian (hs.hermitian j))
    (positiveProjection_idempotent (hs.involution j)) (hs.positive j)).mpr (e _)

theorem same_of_tests (h : Interpolation K H W) (k : Interpolation L G V)
    (hs : Sharp S) (hm : ScalarJointCommutant S) {t : ℝ}
    (e : TestsAgree S W V t) : SameAt W V t := by
  have hc (j) : (V t)ᴴ * W t * S j = S j * ((V t)ᴴ * W t) := by
    have he := (test_iff h k t (positiveProjection_hermitian (hs.hermitian j))
      (positiveProjection_idempotent (hs.involution j)) (hs.positive j)).mp (e j)
    have hd := (same_on_iff_commute h k _ _).mp he
    have hs' : S j = (2 : ℂ) • positiveProjection (S j) - 1 := by
      rw [positiveProjection,smul_smul,mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_smul]
      abel
    rw [hs',Matrix.mul_sub,Matrix.sub_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,hd]
  obtain ⟨c,ce⟩ := hm _ hc
  intro X
  apply (same_on_iff_commute h k t X).mpr
  rw [ce]
  simp

/-- With time one known, one extra irrational time is enough.
Passing these binary tests is equivalent to equality of the
Hermitian generators modulo an arbitrary real scalar. -/
theorem tests_iff_offset [Nonempty I] (h : Interpolation K H W) (k : Interpolation K G V)
    (hs : Sharp S) (hm : ScalarJointCommutant S) {θ : ℝ} (hi : Irrational θ) :
    TestsAgree S W V θ ↔ Offset H G :=
  ⟨fun e => offset_of_agreement h k (agreement_all h k hi (same_of_tests h k hs hm e)),
   fun e => tests_of_same h k hs (agreement_of_offset h k e θ)⟩

theorem identify [Nonempty I] (h : Interpolation K H W) (k : Interpolation K G V)
    (hs : Sharp S) (hm : ScalarJointCommutant S) {θ : ℝ} (hi : Irrational θ)
    (e : TestsAgree S W V θ) (ht : H.trace = G.trace) : H = G :=
  offset_trace ((tests_iff_offset h k hs hm hi).mp e) ht

/-- No trace calibration is needed to infer every finite reference
extension. The scalar ambiguity cancels in the channel. -/
theorem all_references (h : Interpolation K H W) (k : Interpolation K G V)
    (hs : Sharp S) (hm : ScalarJointCommutant S) {θ : ℝ} (hi : Irrational θ)
    (e : TestsAgree S W V θ) (t : ℝ) (d : ℕ) (X : Matrix (I × Fin d) (I × Fin d) ℂ) :
    krausReport (referenceKraus (step W t) d) X =
    krausReport (referenceKraus (step V t) d) X := by
  have he := agreement_all h k hi (same_of_tests h k hs hm e)
  have hw : Implements (step W t) (V t) := by
    apply implements_of_report (k.2.2.2.2.2.1 t)
    intro Y
    simp only [step,krausReport,Finset.univ_unique,Finset.sum_singleton]
    exact he t Y
  have hv : Implements (step V t) (V t) :=
    implements_of_report (k.2.2.2.2.2.1 t) (fun Y => by simp [step,krausReport])
  rw [hw.2.2.2,hv.2.2.2]

theorem test_inputs (h : Interpolation K H W) (t : ℝ)
    {P : Matrix I I ℂ} (ha : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) :
    IsDensity (projectorState P) ∧ IsBinaryEffect (action W t P) := by
  obtain ⟨hb,hbb,_⟩ := projection_action h t ha hp
  refine ⟨⟨projectorState_posSemidef ha hp,projectorState_trace ha hp hn⟩,
    projection_posSemidef hb hbb,projection_posSemidef ?_ ?_⟩
  · simp [IsHermitian,hb.eq]
  · rw [Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,hbb,sub_self,sub_zero]

/-- The preparations and fixed binary selectors exist. Both public
Born arguments give a ReadLaw for their respective branch models. -/
theorem branch_tests (h : Interpolation K H W) (k : Interpolation K G V)
    (hs : Sharp S) (t : ℝ) {read : (Fin 1 × I × I → ℂ) → ℝ} (hr : ReadLaw read) :
    TestsAgree S W V t ↔ ∀ j, ∃ B C D : Matrix I I ℂ,
      B * Bᴴ = projectorState (positiveProjection (S j)) ∧
      Cᴴ * C = action W t (positiveProjection (S j)) ∧
      Dᴴ * D = 1 - action W t (positiveProjection (S j)) ∧
      read (amplitudes (step V t) B C) = 1 := by
  have ht : KrausTracePreserving (step V t) := by
    simp [KrausTracePreserving,step,k.2.2.2.2.2.1]
  have inputs (j) := test_inputs h t (positiveProjection_hermitian (hs.hermitian j))
      (positiveProjection_idempotent (hs.involution j)) (hs.positive j)
  constructor
  · intro e j
    obtain ⟨hρ,hf⟩ := inputs j
    obtain ⟨B,hb⟩ := preparation hρ
    obtain ⟨C,D,hc,hd⟩ := selectors hf
    exact ⟨B,C,D,hb,hc,hd,(read_eq_effect hr ht hρ hf hb hc).trans (e j)⟩
  · intro e j
    obtain ⟨B,C,D,hb,hc,_,he⟩ := e j
    obtain ⟨hρ,hf⟩ := inputs j
    exact (read_eq_effect hr ht hρ hf hb hc).symm.trans he

/-- The sign convention agrees with the public interpolation. -/
def path (H : Matrix I I ℂ) (t : ℝ) := NormedSpace.exp ℝ (t • (Complex.I • H))

theorem path_channel [DecidableEq A] (hh : H.IsHermitian)
    (he : ∀ X, krausReport K X = action (path H) 1 X) :
    Interpolation K H (path H) := by
  have hz : path H 0 = 1 := by simp [path]
  have ha (t s : ℝ) : path H (t+s) = path H t * path H s := by
    unfold path
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute
      (((Commute.refl (Complex.I • H)).smul_left t).smul_right s)
  have hd (t : ℝ) : HasDerivAt (path H) (path H t * (Complex.I • H)) t :=
    hasDerivAt_exp_smul_const (Complex.I • H) t
  have hu (t : ℝ) : (path H t)ᴴ * path H t = 1 := by
    have ht : (path H t)ᴴ = path H (-t) := by
      unfold path
      rw [← Matrix.exp_conjTranspose]
      simp [hh.eq]
    rw [ht, ← ha, neg_add_cancel, hz]
  refine ⟨hh,implements_of_report (hu 1) he,fun _ => rfl,hz,ha,hu,
    continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt),hd⟩

theorem path_step (hh : H.IsHermitian) :
    Interpolation (step (path H) 1) H (path H) :=
  path_channel hh (fun X => by simp [krausReport,step,action])

theorem central_loop (hh : H.IsHermitian) (he : ∀ X, Commute (path H 1) X) :
    Interpolation (fun _ : Fin 1 => 1) H (path H) := by
  apply path_channel hh
  intro X
  have hu := (path_step hh).2.2.2.2.2.1 1
  rw [action,(he X).eq,Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hu]
  simp [krausReport]

theorem loop (hh : H.IsHermitian) (he : path H 1 = 1) :
    Interpolation (fun _ : Fin 1 => 1) H (path H) :=
  central_loop hh (fun X => by rw [he]; exact Commute.one_left X)

/-- The two diagonal entries have opposite angular frequencies, so
both this generator and the zero generator have trace zero. -/
def rates (n : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![(n : ℂ) * (2 * Real.pi), -(n : ℂ) * (2 * Real.pi)]

theorem rates_hermitian (n : ℕ) : (rates n).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rates]

theorem rates_trace (n : ℕ) : (rates n).trace = 0 := by
  simp [rates,Matrix.trace,Fin.sum_univ_two]

theorem rates_ne {n : ℕ} (hn : n ≠ 0) : rates n ≠ 0 := by
  intro h
  have eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [rates,hn,Real.pi_ne_zero] at eq

theorem rates_at {n : ℕ} {m : ℤ} {t : ℝ} (ht : t * n = m) :
    path (rates n) t = 1 := by
  have hn : (t : ℂ) * n = m := by exact_mod_cast ht
  rw [path,rates,← diagonal_smul,← diagonal_smul,Matrix.exp_diagonal]
  apply congrArg diagonal
  funext i
  rw [Pi.coe_exp,NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ,← Complex.exp_eq_exp_ℂ]
  fin_cases i
  · change Complex.exp ((t : ℂ) * (Complex.I * (n * (2 * Real.pi)))) = 1
    rw [show (t : ℂ) * (Complex.I * (n * (2 * Real.pi))) =
      ((t : ℂ) * n) * (2 * Real.pi * Complex.I) by ring,hn]
    exact Complex.exp_int_mul_two_pi_mul_I _
  · change Complex.exp ((t : ℂ) * (Complex.I * (-n * (2 * Real.pi)))) = 1
    rw [show (t : ℂ) * (Complex.I * (-n * (2 * Real.pi))) =
      -(((t : ℂ) * n) * (2 * Real.pi * Complex.I)) by ring,hn,Complex.exp_neg,
      Complex.exp_int_mul_two_pi_mul_I,inv_one]

theorem rates_loop (n : ℕ) : Interpolation (fun _ : Fin 1 => 1) (rates n) (path (rates n)) :=
  loop (rates_hermitian n) (rates_at (m := n) (by simp))

theorem zero_loop :
    Interpolation (fun _ : Fin 1 => 1) (0 : Matrix I I ℂ) (path 0) :=
  loop (by simp) (by simp [path])

theorem rates_rational (q : ℚ) : path (rates q.den) (q : ℝ) = 1 := by
  apply rates_at (m := q.num)
  rw [Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast q.den_ne_zero)]

/-- Every rational second time leaves a traceless two-dimensional
ambiguity. Even the complete matrices of the two paths coincide
at the sampled times. Their state actions must differ elsewhere. -/
theorem rational_obstruction (q : ℚ) :
    let Z := (0 : Matrix (Fin 2) (Fin 2) ℂ)
    let G := rates q.den
    Interpolation (fun _ : Fin 1 => 1) Z (path Z) ∧
    Interpolation (fun _ : Fin 1 => 1) G (path G) ∧
    Z.trace = G.trace ∧ Z ≠ G ∧
    path Z 1 = path G 1 ∧ path Z (q : ℝ) = path G (q : ℝ) ∧
    ¬ (∀ t, SameAt (path Z) (path G) t) := by
  have he : (0 : Matrix (Fin 2) (Fin 2) ℂ).trace = (rates q.den).trace := by
    simp [rates_trace]
  have hn := (rates_ne q.den_ne_zero).symm
  exact ⟨zero_loop,rates_loop _,he,hn,
    by rw [rates_at (m := q.den) (by simp)]; simp [path],
    by rw [rates_rational]; simp [path],
    fun e => hn (offset_trace (offset_of_agreement zero_loop (rates_loop _) e) he)⟩

/-- Sharpness in dimension two. For a scalar-commutant sharp family,
a second time determines the trace-calibrated generator uniformly
over all channels and all interpolations exactly when it is irrational. -/
theorem identifies_iff_irrational {S : J → Matrix (Fin 2) (Fin 2) ℂ}
    (hs : Sharp S) (hm : ScalarJointCommutant S) (θ : ℝ) :
    (∀ {A : Type} [Fintype A] {K : A → Matrix (Fin 2) (Fin 2) ℂ}
      {H G : Matrix (Fin 2) (Fin 2) ℂ} {W V : ℝ → Matrix (Fin 2) (Fin 2) ℂ},
      Interpolation K H W → Interpolation K G V →
      TestsAgree S W V θ → H.trace = G.trace → H = G) ↔ Irrational θ := by
  constructor
  · intro h e
    obtain ⟨q,rfl⟩ := e
    obtain ⟨hw,hv,ht,hne,_,he,_⟩ := rational_obstruction q
    have eq : SameAt (path 0) (path (rates q.den)) (q : ℝ) :=
      fun X => by rw [action,action,he]
    exact hne (h hw hv (tests_of_same hw hv hs eq) ht)
  · intro hi A _ K H G W V h k
    exact identify h k hs hm hi

/-- A pair of complex values acts separately on the image of a
projection and on its complement. -/
def splitScalar {P : Matrix I I ℂ} (hp : P * P = P) : ℂ × ℂ →+* Matrix I I ℂ where
  toFun x := x.1 • P + x.2 • (1 - P)
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,add_smul]; abel
  map_mul' x y := by
    have l : (1-P) * P = 0 := by rw [Matrix.sub_mul,one_mul,hp,sub_self]
    have r : P * (1-P) = 0 := by rw [Matrix.mul_sub,mul_one,hp,sub_self]
    have f : (1-P) * (1-P) = 1-P := by rw [Matrix.sub_mul,one_mul,r,sub_zero]
    simp only [Prod.fst_mul,Prod.snd_mul,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,hp,l,r,f,smul_zero,add_zero,zero_add,smul_smul,mul_comm]

theorem split_turn {P : Matrix I I ℂ} (hp : P * P = P) :
    path ((2 * Real.pi : ℂ) • P) 1 = 1 := by
  have hc : Continuous (splitScalar hp) := by
    change Continuous (fun x : ℂ × ℂ => x.1 • P + x.2 • (1-P))
    fun_prop
  have he := NormedSpace.map_exp ℝ (splitScalar hp) hc (2 * Real.pi * Complex.I, 0)
  change ((_ : ℂ × ℂ).1 • P + (_ : ℂ × ℂ).2 • (1-P)) =
    NormedSpace.exp ℝ (((2 * Real.pi * Complex.I : ℂ) • P + (0 : ℂ) • (1-P))) at he
  simp only [Prod.fst_exp,Prod.snd_exp,NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ,
    ← Complex.exp_eq_exp_ℂ,Complex.exp_two_pi_mul_I,Complex.exp_zero,
    one_smul,zero_smul,add_zero,add_sub_cancel] at he
  rw [path,one_smul,smul_smul,mul_comm Complex.I,← he]

theorem scalar_reference [Nonempty I] (hh : H.IsHermitian) :
    ∃ c : ℝ, H.trace = ((c : ℂ) • (1 : Matrix I I ℂ)).trace := by
  have ht : star H.trace = H.trace := by rw [← Matrix.trace_conjTranspose,hh.eq]
  have hn : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨H.trace.re / Fintype.card I,?_⟩
  rw [trace_smul,trace_one,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_natCast,
    div_mul_cancel₀ _ hn,Complex.conj_eq_iff_re.mp ht]

theorem proper_not_scalar {P : Matrix I I ℂ} (hp : P * P = P) (hz : P ≠ 0) (ho : P ≠ 1)
    (c : ℂ) : P ≠ c • (1 : Matrix I I ℂ) := by
  intro he
  have h : c • P = (1 : ℂ) • P := by
    calc
      _ = (c • (1 : Matrix I I ℂ)) * P := by rw [Matrix.smul_mul,one_mul]
      _ = P := by rw [← he,hp]
      _ = _ := (one_smul _ P).symm
  have hc := smul_left_injective ℂ hz h
  exact ho (by rw [he,hc,one_smul])

theorem commutes_step (h : Interpolation K H W) {X : Matrix I I ℂ}
    (hc : Commute H X) (t : ℝ) : action W t X = X := by
  have he : Commute (W t) X := by
    rw [h.2.2.1]
    exact ((hc.smul_left Complex.I).smul_left t).exp_left ℝ
  rw [action,he.eq,Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp (h.2.2.2.2.2.1 t),mul_one]

/-- A proper common block can rotate invisibly to every test, at
every time. Matching the traces does not remove this ambiguity. -/
theorem invisible_turn [Nonempty I] (hs : Sharp S) (hm : ¬ ScalarJointCommutant S) :
    ∃ H G : Matrix I I ℂ, Interpolation (fun _ : Fin 1 => 1) H (path H) ∧
      Interpolation (fun _ : Fin 1 => 1) G (path G) ∧ H.trace = G.trace ∧
      H ≠ G ∧ (∀ t, TestsAgree S (path H) (path G) t) ∧
      ¬ (∀ t, SameAt (path H) (path G) t) := by
  obtain ⟨P,ha,hp,hz,ho,hc⟩ := common_eigenspace hs.hermitian hm
  let H := (2 * Real.pi : ℂ) • P
  have hh : H.IsHermitian := by simp [H,Matrix.IsHermitian,ha.eq]
  obtain ⟨c,ht⟩ := scalar_reference hh
  let G := (c : ℂ) • (1 : Matrix I I ℂ)
  have hg : G.IsHermitian := by simp [G,Matrix.IsHermitian]
  have cg (X : Matrix I I ℂ) : Commute G X := (Commute.one_left X).smul_left (c : ℂ)
  have hw := loop hh (split_turn hp)
  have hv := central_loop hg (fun X => (((cg X).smul_left Complex.I).smul_left (1 : ℝ)).exp_left ℝ)
  have hn : H ≠ G := by
    intro he
    have he' := congrArg (fun M : Matrix I I ℂ => (2 * Real.pi : ℂ)⁻¹ • M) he
    have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    apply proper_not_scalar hp hz ho ((2 * Real.pi : ℂ)⁻¹ * c)
    simpa only [H,G,smul_smul,inv_mul_cancel₀ hπ,one_smul] using he'
  refine ⟨H,G,hw,hv,ht,hn,?_,fun e => hn (offset_trace (offset_of_agreement hw hv e) ht)⟩
  intro t j
  apply (test_iff hw hv t (positiveProjection_hermitian (hs.hermitian j))
    (positiveProjection_idempotent (hs.involution j)) (hs.positive j)).mpr
  have hP : Commute P (S j) := hc j
  have ch : Commute H (positiveProjection (S j)) :=
    (((Commute.one_right P).add_right hP).smul_right (2 : ℂ)⁻¹).smul_left (2 * Real.pi : ℂ)
  rw [commutes_step hw ch,commutes_step hv (cg _)]

/-- With an incommensurate second observation time, exactly the same
test families that force perfect recovery identify every fixed-trace
generator on the given carrier. -/
theorem identifies_iff_scalar [Nonempty I] (hs : Sharp S) {θ : ℝ} (hi : Irrational θ) :
    (∀ {A : Type} [Fintype A] {K : A → Matrix I I ℂ}
      {H G : Matrix I I ℂ} {W V : ℝ → Matrix I I ℂ},
      Interpolation K H W → Interpolation K G V →
      TestsAgree S W V θ → H.trace = G.trace → H = G) ↔ ScalarJointCommutant S := by
  constructor
  · intro force
    by_contra hm
    obtain ⟨_,_,h,k,ht,hn,he,_⟩ := invisible_turn hs hm
    exact hn (force h k (he θ) ht)
  · intro hm A _ K H G W V h k
    exact identify h k hs hm hi

open Filter
open scoped Topology

def opposed (x : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![(x : ℂ), (↑(x⁻¹) : ℂ)]

theorem opposed_continuous : Continuous opposed := by
  apply Continuous.matrix_diagonal
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val
  · exact continuous_subtype_val.comp continuous_inv

theorem opposed_one : opposed 1 = 1 := by
  apply congrArg diagonal
  funext i
  fin_cases i <;> simp

theorem induced_phase (n : ℕ) (t : ℝ) :
    path (rates n) t = opposed ((Circle.exp (t * (2 * Real.pi))) ^ n) := by
  have hx : ∀ x : Circle, (↑(x ^ n) : ℂ) = (x : ℂ) ^ n :=
    fun x => map_pow Circle.coeHom x n
  rw [path,rates,← diagonal_smul,← diagonal_smul,Matrix.exp_diagonal,opposed]
  apply congrArg diagonal
  funext i
  rw [Pi.coe_exp,NormedSpace.exp_ℝ_ℂ_eq_exp_ℂ_ℂ,← Complex.exp_eq_exp_ℂ]
  fin_cases i
  · change Complex.exp ((t : ℂ) * (Complex.I * (n * (2 * Real.pi)))) = _
    simp only [Fin.zero_eta,Fin.isValue,Matrix.cons_val_zero,hx,Circle.coe_exp,
      ← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_ofNat]
    congr 1
    ring
  · change Complex.exp ((t : ℂ) * (Complex.I * (-n * (2 * Real.pi)))) = _
    simp only [Fin.mk_one,Fin.isValue,Matrix.cons_val_one,Circle.coe_inv,hx,Circle.coe_exp,
      ← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,← Complex.exp_neg]
    congr 1
    ring

/-- Arbitrarily high integer frequencies recur in every neighborhood
of the identity, simultaneously at any finite list of sampling times. -/
theorem recurrent [Finite J] (times : J → ℝ) :
    MapClusterPt (fun _ : J => (1 : Matrix (Fin 2) (Fin 2) ℂ)) atTop
      (fun n : ℕ => fun j => path (rates n) (times j)) := by
  let x : J → Circle := fun j => Circle.exp (times j * (2 * Real.pi))
  let f : (J → Circle) → J → Matrix (Fin 2) (Fin 2) ℂ := fun y j => opposed (y j)
  have hf : Continuous f := continuous_pi fun j => opposed_continuous.comp (continuous_apply j)
  have e : f 1 = fun _ => 1 := funext fun _ => opposed_one
  have h : (fun n : ℕ => fun j => path (rates n) (times j)) =
      f ∘ (fun n : ℕ => x ^ n) := by
    funext n j
    change path (rates n) (times j) = opposed ((x ^ n) j)
    rw [Pi.pow_apply]
    exact induced_phase _ _
  rw [h,← e]
  exact MapClusterPt.continuousAt_comp hf.continuousAt (mapClusterPt_one_atTop_pow x)

/-- Any finite list of real times, even irrational ones, admits
arbitrarily large trace-zero generators that match the identity at
time one exactly and are as close as desired at all the listed
times. The norm is the operator norm on complex Euclidean space. -/
theorem finite_precision [Finite J] (times : J → ℝ) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Matrix (Fin 2) (Fin 2) ℂ,
      Interpolation (fun _ : Fin 1 => 1) G (path G) ∧ G.trace = 0 ∧ B < (G 0 0).re ∧
      path G 1 = 1 ∧ (∀ j, ‖path G (times j) - 1‖ < ε) ∧
      ¬ (∀ t, SameAt (path 0) (path G) t) := by
  have he : ∀ᶠ y in 𝓝 (fun _ : J => (1 : Matrix (Fin 2) (Fin 2) ℂ)),
      ∀ j, ‖y j - 1‖ < ε := by
    rw [Filter.eventually_all]
    intro j
    exact ((continuous_apply j).sub continuous_const).norm.continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  have hbig : Tendsto (fun n : ℕ => (rates n 0 0).re) atTop atTop := by
    simp only [rates,diagonal_apply_eq,cons_val_zero,← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul,← Complex.ofReal_natCast,Complex.ofReal_re]
    exact tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  obtain ⟨n,ha,hb,hn⟩ := (((recurrent times).frequently he).and_eventually
    ((hbig.eventually (eventually_gt_atTop B)).and (eventually_gt_atTop 0))).exists
  refine ⟨rates n,rates_loop n,rates_trace n,hb,rates_at (m := n) (by simp),ha,?_⟩
  intro a
  exact rates_ne hn.ne' (offset_trace (offset_of_agreement zero_loop (rates_loop n) a)
    (by simp [rates_trace])).symm

/-- The test at time one can itself replace the known endpoint if
the same family is used at the second time. -/
theorem identify_from_two [Nonempty I] (hh : H.IsHermitian) (hg : G.IsHermitian)
    (hs : Sharp S) (hm : ScalarJointCommutant S) {θ : ℝ} (hi : Irrational θ)
    (ht : H.trace = G.trace) (h1 : TestsAgree S (path H) (path G) 1)
    (hθ : TestsAgree S (path H) (path G) θ) : H = G := by
  have h := path_step hh
  have k := path_step hg
  exact offset_trace (offset_of_agreement h k (two_times h k hi
    (same_of_tests h k hs hm h1) (same_of_tests h k hs hm hθ))) ht

def errors (S : J → Matrix I I ℂ) (t : ℝ) (H G : Matrix I I ℂ) (j : J) : ℝ :=
  effectProbability (step (path G) t) (projectorState (positiveProjection (S j)))
    (action (path H) t (positiveProjection (S j))) - 1

/-- Joint error of the energy reference and the two finite sets
of fixed effects. Its norm is the maximum component error. -/
def mismatch (S : J → Matrix I I ℂ) (θ : ℝ) (x : Matrix I I ℂ × Matrix I I ℂ) :
    ℂ × (J → ℝ) × (J → ℝ) :=
  (x.1.trace - x.2.trace, errors S 1 x.1 x.2, errors S θ x.1 x.2)

theorem continuous_mismatch (S : J → Matrix I I ℂ) (θ : ℝ) :
    Continuous (mismatch S θ) := by
  have ha (P : Matrix I I ℂ) (t : ℝ) :
      Continuous (fun H => action (path H) t P) := by
    have hp : Continuous (fun H : Matrix I I ℂ => path H t) := by
      unfold path
      fun_prop
    exact (hp.mul continuous_const).mul hp.matrix_conjTranspose
  have he (t : ℝ) : Continuous
      (fun x : Matrix I I ℂ × Matrix I I ℂ => errors S t x.1 x.2) := by
    apply continuous_pi
    intro j
    simp only [errors,effectProbability,report_state]
    exact (Complex.continuous_re.comp (((ha _ t).comp continuous_fst).mul
      (continuous_const.smul ((ha _ t).comp continuous_snd))).matrix_trace).sub continuous_const
  exact (continuous_fst.matrix_trace.sub continuous_snd.matrix_trace).prodMk
    ((he 1).prodMk (he θ))

theorem mismatch_zero [Nonempty I] (hh : H.IsHermitian) (hg : G.IsHermitian)
    (hs : Sharp S) (hm : ScalarJointCommutant S) {θ : ℝ} (hi : Irrational θ)
    (he : mismatch S θ (H,G) = 0) : H = G := by
  have ht : H.trace - G.trace = 0 := congrArg Prod.fst he
  have h1 : errors S 1 H G = 0 := congrArg (fun x => x.2.1) he
  have hθ : errors S θ H G = 0 := congrArg (fun x => x.2.2) he
  exact identify_from_two hh hg hs hm hi (sub_eq_zero.mp ht)
    (fun j => sub_eq_zero.mp (congrFun h1 j))
    (fun j => sub_eq_zero.mp (congrFun hθ j))

/-- On bounded sets, the identification from two times is stable
uniformly over all candidate and actual Hermitian generators. The
trace and both sets of probabilities may all have error. Compactness
gives existence of a tolerance, without a numerical rate. -/
theorem stable [Nonempty I] [Fintype J] (hs : Sharp S) (hm : ScalarJointCommutant S)
    {θ : ℝ} (hi : Irrational θ) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ H G : Matrix I I ℂ,
      H.IsHermitian → G.IsHermitian → ‖H‖ ≤ B → ‖G‖ ≤ B →
      ‖H.trace - G.trace‖ < δ → (∀ j, |errors S 1 H G j| < δ) →
      (∀ j, |errors S θ H G j| < δ) → ‖H - G‖ < ε := by
  let D := {x : Matrix I I ℂ × Matrix I I ℂ |
    x.1.IsHermitian ∧ x.2.IsHermitian ∧ ε ≤ ‖x.1 - x.2‖}
  have hd : IsClosed D :=
    (isClosed_eq continuous_fst.matrix_conjTranspose continuous_fst).inter
      ((isClosed_eq continuous_snd.matrix_conjTranspose continuous_snd).inter
        (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm))
  have hc := (isCompact_closedBall (0 : Matrix I I ℂ × Matrix I I ℂ) B).inter_right hd
  have hp : ∀ x ∈ Metric.closedBall (0 : Matrix I I ℂ × Matrix I I ℂ) B ∩ D,
      0 < ‖mismatch S θ x‖ := by
    rintro ⟨H,G⟩ ⟨_,hh,hg,hge⟩
    apply norm_pos_iff.mpr
    intro e
    have eq : H = G := mismatch_zero hh hg hs hm hi e
    change ε ≤ ‖H - G‖ at hge
    rw [eq,sub_self,norm_zero] at hge
    exact hε.not_ge hge

  obtain ⟨δ,hδ,hlo⟩ := hc.exists_forall_le' (continuous_mismatch S θ).norm.continuousOn hp
  refine ⟨δ,hδ,?_⟩
  intro H G hh hg hb hc ht h1 hθ
  have hsmall : ‖mismatch S θ (H,G)‖ < δ := by
    simp only [mismatch,Prod.norm_def,max_lt_iff,pi_norm_lt_iff hδ,Real.norm_eq_abs]
    exact ⟨ht,h1,hθ⟩
  by_contra! hn
  have hball : (H,G) ∈ Metric.closedBall (0 : Matrix I I ℂ × Matrix I I ℂ) B := by
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    exact ⟨hb,hc⟩
  exact hsmall.not_ge (hlo (H,G) ⟨hball,hh,hg,hn⟩)

end

end RecognitionPhysics.Derivation.Quantum.Generator
