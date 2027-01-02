import RecognitionPhysics.Derivation.Quantum.GeneratorRate
import RecognitionPhysics.Derivation.Quantum.ThreeSharpRate

/-!
# A generator bound from finite observations

Each observation measures a fixed transported projection. The rank-weighted
error gives exactly the squared commutator penalty, up to a factor of two.
A spectral gap converts this to a phase estimate at the observation time.
-/

namespace RecognitionPhysics.Derivation.Quantum.GeneratorRate

open Matrix UnitaryStep SharpCriterion Generator
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

variable {I A J : Type} [Fintype I] [DecidableEq I] [Fintype A]
  {K L : A → Matrix I I ℂ} {H G : Matrix I I ℂ} {W V : ℝ → Matrix I I ℂ}

open SharpRate BornBridge
open RecognitionPhysics.Consciousness.CalibratedDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel

theorem gram_norm [Nonempty I] (X : Matrix I I ℂ) (hx : X.PosSemidef) : ‖X‖ ≤ X.trace.re := by
  let d := hx.isHermitian.eigenvalues
  let U := Unitary.conjStarAlgAut ℂ (Matrix I I ℂ) hx.isHermitian.eigenvectorUnitary
  have he : X = U (diagonal fun i => (d i : ℂ)) := hx.isHermitian.spectral_theorem
  have ht : X.trace.re = ∑ i, d i := by
    rw [hx.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
    exact Finset.sum_congr rfl (fun _ _ => Complex.ofReal_re _)
  have bound (D : Matrix I I ℂ) : ‖U D‖ ≤ ‖D‖ := by
    let V := hx.isHermitian.eigenvectorUnitary
    have hv : ‖(V : Matrix I I ℂ)‖ = 1 := CStarRing.norm_of_mem_unitary V.property
    change ‖(V : Matrix I I ℂ) * D * star (V : Matrix I I ℂ)‖ ≤ _
    apply (norm_mul_le _ _).trans
    rw [norm_star,hv,mul_one]
    apply (norm_mul_le _ _).trans
    rw [hv,one_mul]
  rw [ht,he]
  apply (bound _).trans
  rw [Matrix.l2_opNorm_diagonal]
  have hn (i : I) : 0 ≤ d i := hx.eigenvalues_nonneg i
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => hn i))).mpr
  intro i
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn i)]
  exact Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)

theorem energy_bound [Nonempty I] (X : Matrix I I ℂ) : ‖X‖ ^ 2 ≤ energy X := by
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self]
  exact gram_norm _ (posSemidef_conjTranspose_mul_self _)

theorem energy_invariant {U V : Matrix I I ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (X : Matrix I I ℂ) :
    energy (U * X * V) = energy X := by
  have e : (U * X)ᴴ * (U * X) = Xᴴ * X := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,one_mul]
  have f : (U * X * V)ᴴ * (U * X * V) = Vᴴ * (Xᴴ * X) * V := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Vᴴ,e]
  rw [energy,f,trace_mul_cycle,← Matrix.mul_assoc,Matrix.mul_eq_one_comm.mp hv,one_mul]
  rfl

theorem commutator_energy (h : Interpolation K H W) (k : Interpolation L G V)
    (t : ℝ) (P : Matrix I I ℂ) :
    energy (P * ((V t)ᴴ * W t) - (V t)ᴴ * W t * P) =
      energy (action V t P - action W t P) := by
  have hu := h.2.2.2.2.2.1 t
  have hv := k.2.2.2.2.2.1 t
  have e : (V t)ᴴ * (action V t P - action W t P) * W t =
      P * ((V t)ᴴ * W t) - (V t)ᴴ * W t * P := by
    simp only [action,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,hu,mul_one]
    rw [← Matrix.mul_assoc (V t)ᴴ (V t),hv,one_mul]
  rw [← e]
  exact energy_invariant (by rw [conjTranspose_conjTranspose,Matrix.mul_eq_one_comm.mp hv]) hu _

theorem observation (h : Interpolation K H W) (k : Interpolation L G V)
    (t : ℝ) {P : Matrix I I ℂ} (ha : P.IsHermitian) (hp : P * P = P) (hn : P ≠ 0) :
    energy (P * ((V t)ᴴ * W t) - (V t)ᴴ * W t * P) =
      2 * P.trace.re * (1 - effectProbability (step V t) (projectorState P) (action W t P)) := by
  obtain ⟨hb,hbb,hbt⟩ := projection_action h t ha hp
  obtain ⟨hc,hcc,hct⟩ := projection_action k t ha hp
  have hz := projection_trace_ne_zero ha hp hn
  have hr : (P.trace.re : ℂ) = P.trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp (projection_posSemidef ha hp).trace_nonneg).2
  have e : P.trace.re * effectProbability (step V t) (projectorState P) (action W t P) =
      (action W t P * action V t P).trace.re := by
    rw [effectProbability,report_state,Matrix.mul_smul,trace_smul,smul_eq_mul]
    have r (x : ℝ) (z : ℂ) : x * z.re = ((x : ℂ) * z).re := by simp
    rw [r,hr,← mul_assoc,mul_inv_cancel₀ hz,one_mul]
  rw [commutator_energy h k,energy,conjTranspose_sub,hc.eq,hb.eq,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,hbb,hcc,
    trace_sub,trace_sub,trace_sub,trace_mul_comm (action V t P),hbt,hct]
  simp only [Complex.sub_re]
  linarith

variable [Fintype J] {S : J → Matrix I I ℂ}

/-- The coefficients here are the ranks of the tested projections. -/
def loss (S : J → Matrix I I ℂ) (t : ℝ) (H G : Matrix I I ℂ) : ℝ :=
  ∑ j, (positiveProjection (S j)).trace.re * (-errors S t H G j)

theorem penalty_eq (hh : H.IsHermitian) (hg : G.IsHermitian) (hs : Sharp S) (t : ℝ) :
    penalty S ((path G t)ᴴ * path H t) = 2 * loss S t H G := by
  rw [loss,Finset.mul_sum,penalty]
  apply Finset.sum_congr rfl
  intro j _
  rw [observation (path_step hh) (path_step hg) t
    (positiveProjection_hermitian (hs.hermitian j))
    (positiveProjection_idempotent (hs.involution j)) (hs.positive j),errors,neg_sub, mul_assoc]

variable [Nonempty I] {κ : ℝ}

theorem near_of_loss (hh : H.IsHermitian) (hg : G.IsHermitian) (hs : Sharp S)
    (hk : 0 < κ) (gap : Gap S κ) (t : ℝ) :
    Near (path H) (path G) t (Real.sqrt (2 * loss S t H G / κ)) := by
  let T := (path G t)ᴴ * path H t
  have hn : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  let c := T.trace / (Fintype.card I : ℂ)
  have hw := path_step hh
  have hv := path_step hg
  have hc : ‖c‖ ≤ 1 := by
    unfold c
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ hn,one_mul]
    apply (trace_bound T).trans
    apply mul_le_of_le_one_right hn.le
    apply (norm_mul_le _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose,unit_norm hw,unit_norm hv,mul_one]
  have hd : ‖residual T‖ ^ 2 ≤ 2 * loss S t H G / κ := by
    apply (energy_bound _).trans
    rw [le_div_iff₀ hk,mul_comm,← penalty_eq hh hg hs]
    exact residual_gap gap T
  have hr : path G t * residual T = path H t - c • path G t := by
    change path G t * (T - c • (1 : Matrix I I ℂ)) = _
    unfold T
    rw [Matrix.mul_sub,Matrix.mul_smul,mul_one,← Matrix.mul_assoc,
      Matrix.mul_eq_one_comm.mp (hv.2.2.2.2.2.1 t),one_mul]
  refine ⟨c,hc,?_⟩
  rw [← hr]
  apply (norm_mul_le _ _).trans
  rw [unit_norm hv,one_mul]
  exact Real.le_sqrt_of_sq_le hd

/-- A bound for any positive short return to the origin. The two errors use
fixed effects determined by H. The trace term allows an imperfect calibration. -/
theorem finite_bound (hh : H.IsHermitian) (hg : G.IsHermitian) (hs : Sharp S)
    (hk : 0 < κ) (gap : Gap S κ) {t θ : ℝ} (m n : ℤ)
    (ht : t = m + n * θ) (hpos : 0 < t) (hsml : 4 * (‖H‖ + ‖G‖) * t ≤ 1) :
    ‖H - G‖ ≤
      4 * (|(m : ℝ)| * Real.sqrt (2 * loss S 1 H G / κ) +
        |(n : ℝ)| * Real.sqrt (2 * loss S θ H G / κ)) / t +
      2 * ‖H.trace - G.trace‖ / Fintype.card I :=
  two_samples (path_step hh) (path_step hg)
    (near_of_loss hh hg hs hk gap 1) (near_of_loss hh hg hs hk gap θ) m n ht hpos hsml

/-- The gap and both integer coefficients are chosen before the two generators.
The estimate accounts separately for the trace and the two sets of probabilities. -/
theorem uniform_bound (hs : Sharp S) (hm : ScalarJointCommutant S)
    {θ : ℝ} (hi : Irrational θ) (B : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ Gap S κ ∧ ∃ m n : ℤ, ∃ t : ℝ, t = m + n * θ ∧ 0 < t ∧
      ∀ H G : Matrix I I ℂ, H.IsHermitian → G.IsHermitian → ‖H‖ ≤ B → ‖G‖ ≤ B →
      ‖H - G‖ ≤
        4 * (|(m : ℝ)| * Real.sqrt (2 * loss S 1 H G / κ) +
          |(n : ℝ)| * Real.sqrt (2 * loss S θ H G / κ)) / t +
        2 * ‖H.trace - G.trace‖ / Fintype.card I := by
  obtain ⟨c,hc,hgap⟩ := exists_gap hm
  obtain ⟨m,n,t,ht,hpos,hsml⟩ := short_time hi (B + B)
  refine ⟨c,hc,hgap,m,n,t,ht,hpos,?_⟩
  intro H G hh hg hH hG
  apply finite_bound hh hg hs hc hgap m n ht hpos
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add hH hG) (by norm_num : (0:ℝ) ≤ 4)) hpos.le) hsml

open ThreeSharpDecisions

/-- Three fixed tests on a cyclic index set. The numerical gap suffices
without computing a spectrum for the chosen pair of generators. -/
theorem three_measurements {d : ℕ} [NeZero d] (hd : 3 ≤ d)
    {X Y : Matrix (ZMod d) (ZMod d) ℂ} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    {t θ : ℝ} (m n : ℤ) (ht : t = m + n * θ) (hpos : 0 < t)
    (hsml : 4 * (‖X‖ + ‖Y‖) * t ≤ 1) :
    ‖X - Y‖ ≤ 4 * (|(m : ℝ)| * Real.sqrt (2 * loss (tests d) 1 X Y * ((d : ℝ) * (2 * d + 1))) +
      |(n : ℝ)| * Real.sqrt (2 * loss (tests d) θ X Y * ((d : ℝ) * (2 * d + 1)))) / t +
      2 * ‖X.trace - Y.trace‖ / d := by
  have h := finite_bound hx hy (sharp_three hd) (by positivity)
    three_gap m n ht hpos hsml
  simpa only [div_div_eq_mul_div,div_one,ZMod.card] using h

end

end RecognitionPhysics.Derivation.Quantum.GeneratorRate
