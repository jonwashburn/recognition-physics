import RecognitionPhysics.Derivation.Quantum.BornDecision
import RecognitionPhysics.Derivation.Quantum.CubeUnitaryLog

/-!
# Exact recovery on a fixed finite carrier

A channel which can be undone on all matrices of a fixed finite carrier
acts by a single unitary on that carrier. The same description works on
all finite reference extensions. No time parameter is assumed.
-/

namespace RecognitionPhysics.Derivation.Quantum.UnitaryStep

open RecognitionPhysics.Consciousness.KrausScalarGramRecovery
open RecognitionPhysics.Consciousness.FiniteDecisionRecovery
open RecognitionPhysics.Consciousness.FiniteRecoveryChannel
open RecognitionPhysics.Consciousness.SpectralKrausNormalization
open RecognitionPhysics.Consciousness.SharpDecisionRecovery
open SharpCriterion BornBridge Matrix

open scoped ComplexOrder

noncomputable section

variable {I O A B : Type} [Fintype I] [Fintype O] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq O]

/-- Each Kraus matrix of an identity map is scalar. Testing the matrix
units gives the Gram matrix of all the entries across Kraus indices. -/
theorem identity_scalar (T : B → Matrix I I ℂ)
    (h : ∀ X, krausReport T X = X) (i₀ : I) (b : B) :
    T b = T b i₀ i₀ • (1 : Matrix I I ℂ) := by
  have gram (i j k l : I) :
      ∑ c, T c i j * star (T c k l) = if i = j ∧ k = l then 1 else 0 := by
    have e := congrArg (fun M : Matrix I I ℂ => M i k) (h (fun u v => if u = j then (if v = l then 1 else 0) else 0))
    simpa [krausReport, Matrix.sum_apply, Matrix.mul_apply, ite_and, mul_ite, ite_mul] using e
  ext i j
  by_cases hij : i = j
  · subst j
    let v : B → ℂ := fun c => T c i i - T c i₀ i₀
    have hz : v ⬝ᵥ star v = 0 := by
      simp only [dotProduct, v, Pi.star_apply, star_sub, sub_mul, mul_sub,
        Finset.sum_sub_distrib, gram, and_self, ite_true]
      ring
    have hv : v = 0 := dotProduct_self_star_eq_zero.mp hz
    simpa using (sub_eq_zero.mp (show T b i i - T b i₀ i₀ = 0 from congrFun hv b))
  · have hz : (fun c => T c i j) ⬝ᵥ star (fun c => T c i j) = 0 := by
      simpa [dotProduct, hij] using gram i j i j
    have hv := dotProduct_self_star_eq_zero.mp hz
    simpa [Matrix.one_apply,hij] using congrFun hv b

/-- The decoder's completeness converts the scalar identity branches
into the scalar Gram relation, even for rectangular channels. -/
theorem recovery_scalarGram (K : A → Matrix O I ℂ) (h : FullRecoveryTarget K)
    (i₀ : I) (a b : A) : (K a)ᴴ * K b = scalarGram K i₀ a b • (1 : Matrix I I ℂ) := by
  obtain ⟨n,R,hR,hleft,_⟩ := h
  let T : Fin n × A → Matrix I I ℂ := fun p => R p.1 * K p.2
  have ht (X : Matrix I I ℂ) : krausReport T X = X := by
    conv_rhs => rw [← hleft X]
    simp only [krausReport, Fintype.sum_prod_type, T, conjTranspose_mul,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  let c := ∑ r, star (T (r,a) i₀ i₀) * T (r,b) i₀ i₀
  have hc : (K a)ᴴ * K b = c • (1 : Matrix I I ℂ) := by
    calc
      _ = (K a)ᴴ * (∑ r, (R r)ᴴ * R r) * K b := by rw [show ∑ r, (R r)ᴴ * R r = 1 from hR, Matrix.mul_one]
      _ = ∑ r, (T (r,a))ᴴ * T (r,b) := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, T, conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        unfold c
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs => rw [identity_scalar T ht i₀ (r,a), identity_scalar T ht i₀ (r,b)]
        simp [smul_smul, mul_comm]
  have he : scalarGram K i₀ a b = c := by
    change ((K a)ᴴ * K b) i₀ i₀ = c
    rw [hc]
    simp
  rw [he,hc]

/-- The exact criterion for a finite trace-preserving channel and
an arbitrary finite output space. -/
theorem recovery_iff_scalarGram [DecidableEq A] (K : A → Matrix O I ℂ)
    (hk : KrausTracePreserving K) (i₀ : I) :
    FullRecoveryTarget K ↔ ∀ a b, (K a)ᴴ * K b = scalarGram K i₀ a b • (1 : Matrix I I ℂ) :=
  ⟨fun h => recovery_scalarGram K h i₀, trace_preserving_scalarGram_fullRecovery K i₀ hk⟩


/-- An exact description of the step including every reference sector. -/
def Implements (K : A → Matrix I I ℂ) (U : Matrix I I ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
  (∀ X, krausReport K X = U * X * Uᴴ) ∧
  ∀ d (X : Matrix (I × Fin d) (I × Fin d) ℂ),
    krausReport (referenceKraus K d) X =
      let V := Matrix.kronecker U (1 : Matrix (Fin d) (Fin d) ℂ)
      V * X * Vᴴ

theorem implements_of_report [DecidableEq A] {K : A → Matrix I I ℂ} {U : Matrix I I ℂ}
    (hu : Uᴴ * U = 1) (h : ∀ X, krausReport K X = U * X * Uᴴ) : Implements K U := by
  refine ⟨hu, Matrix.mul_eq_one_comm.mp hu, h, ?_⟩
  intro d X
  let L : Fin 1 → Matrix I I ℂ := fun _ => U
  have e : krausReport (referenceKraus K d) X = krausReport (referenceKraus L d) X := by
    ext ⟨i,r⟩ ⟨j,s⟩
    have t := reference_slice K d X r s
    rw [h, show U * (show Matrix I I ℂ from fun i j => X (i,r) (j,s)) * Uᴴ =
      krausReport L (fun i j => X (i,r) (j,s)) by simp [L, krausReport],
      ← reference_slice] at t
    exact congrFun (congrFun t i) j
  rw [e]
  simp [krausReport, referenceKraus, L]

theorem Implements.recovers [DecidableEq A] {K : A → Matrix I I ℂ} {U : Matrix I I ℂ}
    (hu : Implements K U) : FullRecoveryTarget K := by
  let R : Fin 1 → Matrix I I ℂ := fun _ => Uᴴ
  have hR : KrausTracePreserving R := by simp [KrausTracePreserving, R, hu.2.1]
  have hleft (X) : krausReport R (krausReport K X) = X := by
    rw [hu.2.2.1]
    simp [R, krausReport, Matrix.mul_assoc, hu.1]
    rw [← Matrix.mul_assoc, hu.1, one_mul]
  exact ⟨1,R,hR,hleft,reference_leftInverse K R hleft⟩

/-- A reversible channel cannot reduce the dimension. Below twice
the input dimension, it must be one isometric conjugation. -/
theorem recovery_dimension [Nonempty I] [DecidableEq A] (K : A → Matrix O I ℂ)
    (hk : KrausTracePreserving K) (h : FullRecoveryTarget K) :
    Fintype.card I ≤ Fintype.card O ∧
    (Fintype.card O < 2 * Fintype.card I →
      ∃ V : Matrix O I ℂ, Vᴴ * V = 1 ∧ ∀ X, krausReport K X = V * X * Vᴴ) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨L,p,hp,hL,hreport,hsum⟩ := spectral_kraus K (scalarGram K i)
    (scalarGram_posSemidef K i) (recovery_scalarGram K h i)
  have hw := normalizedWeight_sum p (hsum.trans (scalarGram_trace_one K i hk))
  obtain ⟨a,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ a : {a // p a ≠ 0}, normalizedWeight p a) ≠ 0 from hw ▸ one_ne_zero)
  let V := normalizedKraus L p
  have hg (a b : {a // p a ≠ 0}) : (V a)ᴴ * V b = if a = b then 1 else 0 :=
    normalizedKraus_gram L p hp hL a b
  have hu (b) : (V b)ᴴ * V b = 1 := by simp [hg]
  have size (T : Type) [Fintype T] [DecidableEq T] (W : Matrix O T ℂ)
      (e : Wᴴ * W = 1) : Fintype.card T ≤ Fintype.card O := by
    have ht := (Matrix.rank_mul_le_right Wᴴ W).trans W.rank_le_card_height
    rwa [e, Matrix.rank_one] at ht
  refine ⟨size I (V a) (hu a), ?_⟩
  intro small
  have bound := size _ _ (orthogonalDilation_isometry V hg)
  rw [Fintype.card_prod] at bound
  have uniq (b) : V b = V a := by
    by_cases he : b = a
    · rw [he]
    have two : 2 ≤ Fintype.card {a // p a ≠ 0} :=
      Fintype.one_lt_card_iff_nontrivial.mpr ⟨b,a,he⟩
    exact (small.not_ge ((show 2 * Fintype.card I ≤ _ from
      by rw [mul_comm]; exact Nat.mul_le_mul_left _ two).trans bound)).elim
  refine ⟨V a,hu a,?_⟩
  intro X
  rw [← hreport, normalizedKraus_report L p hp hL]
  change (∑ b, normalizedWeight p b • (V b * X * (V b)ᴴ)) = _
  calc
    _ = ∑ b, normalizedWeight p b • (V a * X * (V a)ᴴ) :=
      Finset.sum_congr rfl fun b _ => by rw [uniq b]
    _ = _ := by rw [← Finset.sum_smul, hw, one_smul]

/-- In equal dimensions the one remaining isometry is unitary. -/
theorem square_unitary [Nonempty I] [DecidableEq A] (K : A → Matrix I I ℂ)
    (hk : KrausTracePreserving K) (h : FullRecoveryTarget K) :
    ∃ U, Implements K U := by
  have hi : 0 < Fintype.card I := Fintype.card_pos
  obtain ⟨V,hv,he⟩ := (recovery_dimension K hk h).2 (by omega)
  exact ⟨V,implements_of_report hv he⟩

theorem recovery_iff_unitary [Nonempty I] [DecidableEq A] (K : A → Matrix I I ℂ)
    (hk : KrausTracePreserving K) : FullRecoveryTarget K ↔ ∃ U, Implements K U :=
  ⟨square_unitary K hk, fun ⟨_,h⟩ => h.recovers⟩


variable {J : Type} {S : J → Matrix I I ℂ}

/-- Necessity as well as sufficiency of the symmetry hypothesis on
square channels. A nonscalar commutant allows irreversible dephasing. -/
theorem sharp_unitary_criterion [Nonempty I] (hs : Sharp S) :
    ScalarJointCommutant S ↔
      ∀ {B : Type} [Fintype B] [DecidableEq B] (K : B → Matrix I I ℂ),
        KrausTracePreserving K → PerfectSharpDecisions K S → ∃ U, Implements K U := by
  constructor
  · intro hm B _ _ K hk hp
    exact square_unitary K hk ((recovery_iff hs).mpr hm K hk hp)
  · intro h
    by_contra hn
    obtain ⟨P,_,_,_,_,hk,hp,hf⟩ := sharp_counterexample hs hn
    obtain ⟨U,hu⟩ := h _ hk hp
    exact hf hu.recovers

theorem branch_unitary [Nonempty I] [DecidableEq A] {K : A → Matrix I I ℂ}
    {read : (A × I × I → ℂ) → ℝ} {available : J → Set (Matrix I I ℂ)} {a c : J → ℝ}
    (hr : ReadLaw read) (hk : KrausTracePreserving K) (hs : Sharp S)
    (hm : ScalarJointCommutant S) (hd : BranchData read K S available a c (fun j => |c j|)) :
    ∃ U, Implements K U :=
  square_unitary K hk (full_recovery hr hk hs hm hd)

open scoped Matrix.Norms.L2Operator

/-- One possible interpolation through a unitary step. Time one is the
given channel. Neither a preferred logarithm nor a physical clock is assumed. -/
def Interpolation (K : A → Matrix I I ℂ) (H : Matrix I I ℂ) (W : ℝ → Matrix I I ℂ) : Prop :=
  H.IsHermitian ∧ Implements K (W 1) ∧
  (∀ t, W t = NormedSpace.exp ℝ (t • (Complex.I • H))) ∧
  W 0 = 1 ∧ (∀ t s, W (t+s) = W t * W s) ∧
  (∀ t, (W t)ᴴ * W t = 1) ∧ Continuous W ∧
  ∀ t, HasDerivAt W (W t * (Complex.I • H)) t

theorem Implements.interpolation {K : A → Matrix I I ℂ} {U : Matrix I I ℂ}
    (h : Implements K U) : ∃ H W, Interpolation K H W := by
  obtain ⟨H,hh,he⟩ := CubeUnitaryLog.exists_hermitian_log U h.1
  let W (t : ℝ) := NormedSpace.exp ℝ (t • (Complex.I • H))
  have hw : W 1 = U := by simpa [W] using he
  have hz : W 0 = 1 := by simp [W]
  have ha (t s : ℝ) : W (t+s) = W t * W s := by
    unfold W
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute
      (((Commute.refl (Complex.I • H)).smul_left t).smul_right s)
  have hd (t : ℝ) : HasDerivAt W (W t * (Complex.I • H)) t :=
    hasDerivAt_exp_smul_const (Complex.I • H) t
  refine ⟨H,W,hh,hw.symm ▸ h,fun _ => rfl,hz,ha,?_,continuous_iff_continuousAt.mpr
    (fun t => (hd t).continuousAt),hd⟩
  intro t
  have ht : (W t)ᴴ = W (-t) := by
    unfold W
    rw [← Matrix.exp_conjTranspose]
    simp [hh.eq]
  rw [ht, ← ha, neg_add_cancel, hz]

theorem branch_interpolation [Nonempty I] [DecidableEq A] {K : A → Matrix I I ℂ}
    {read : (A × I × I → ℂ) → ℝ} {available : J → Set (Matrix I I ℂ)} {a c : J → ℝ}
    (hr : ReadLaw read) (hk : KrausTracePreserving K) (hs : Sharp S)
    (hm : ScalarJointCommutant S) (hd : BranchData read K S available a c (fun j => |c j|)) :
    ∃ H W, Interpolation K H W := by
  obtain ⟨_,hu⟩ := branch_unitary hr hk hs hm hd
  exact hu.interpolation


/-- A recovery transfers every sharp decision to the output by pulling its
effect back along the decoder. Available effects here are unrestricted. -/
theorem recovery_perfect {K : A → Matrix O I ℂ} (h : FullRecoveryTarget K)
    (hs : Sharp S) : PerfectSharpDecisions K S := by
  obtain ⟨n,R,hR,hleft,_⟩ := h
  let pull (F : Matrix I I ℂ) := ∑ r, (R r)ᴴ * F * R r
  have pos (F : Matrix I I ℂ) (hf : F.PosSemidef) : (pull F).PosSemidef :=
    Matrix.posSemidef_sum _ fun _ _ => hf.conjTranspose_mul_mul_same _
  have comp (F) : pull (1 - F) = 1 - pull F := by
    simp only [pull, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Finset.sum_sub_distrib,
      show ∑ r, (R r)ᴴ * R r = 1 from hR]
  have tr (F X : Matrix I I ℂ) : (pull F * krausReport K X).trace = (F * X).trace := by
    conv_rhs => rw [← hleft X]
    have transport (Y : Matrix O O ℂ) : (pull F * Y).trace = (F * krausReport R Y).trace := by
      simp only [pull, krausReport, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    exact transport _
  have test := SharpDephasing.dephase_perfect Matrix.isHermitian_one (one_mul _) S
    hs.hermitian hs.involution hs.positive (by simp)
  intro j
  obtain ⟨F,hf,hg,hp,hn⟩ := test j
  refine ⟨pull F,pos F hf,by rw [← comp]; exact pos _ hg,?_,?_⟩
  · rw [tr]
    simpa [SharpDephasing.dephase_report Matrix.isHermitian_one] using hp
  · rw [tr]
    simpa [SharpDephasing.dephase_report Matrix.isHermitian_one] using hn

/-- Equal incoherent weights on two copies of the same input. -/
def twoCopies (I : Type) [DecidableEq I] (b : Bool) : Matrix (I × Bool) I ℂ :=
  fun i j => if i.1 = j ∧ i.2 = b then (1 + Complex.I) / 2 else 0

theorem twoCopies_gram (a b : Bool) :
    (twoCopies I a)ᴴ * twoCopies I b =
      (if a = b then (2 : ℂ)⁻¹ else 0) • (1 : Matrix I I ℂ) := by
  ext i j
  cases a <;> cases b <;> by_cases h : i = j <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, twoCopies,
      h, mul_ite] <;> ring_nf
  all_goals first | solve | tauto | norm_num [Complex.I_sq, show (starRingEnd ℂ) 2 = 2 by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]]

theorem twoCopies_identity :
    krausReport (twoCopies I) 1 = (2 : ℂ)⁻¹ • (1 : Matrix (I × Bool) (I × Bool) ℂ) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> by_cases h : i = j <;>
    simp [krausReport, Matrix.mul_apply, twoCopies,
      h, ite_mul] <;> ring_nf
  all_goals first | solve | tauto | norm_num [Complex.I_sq, show (starRingEnd ℂ) 2 = 2 by rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]]


/-- At twice the input dimension all sharp decisions can survive and
all references can be recovered, yet no single isometry acts this way.
The image of the identity is half the identity, hence not a projection. -/
theorem doubled_boundary [Nonempty I] (hs : Sharp S) :
    KrausTracePreserving (twoCopies I) ∧ FullRecoveryTarget (twoCopies I) ∧
    PerfectSharpDecisions (twoCopies I) S ∧
    ¬ ∃ V : Matrix (I × Bool) I ℂ, Vᴴ * V = 1 ∧
      ∀ X, krausReport (twoCopies I) X = V * X * Vᴴ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have hk : KrausTracePreserving (twoCopies I) := by
    unfold KrausTracePreserving
    simp only [twoCopies_gram, ite_true, Fintype.sum_bool]
    rw [← add_smul, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul]
  have hr : FullRecoveryTarget (twoCopies I) := by
    apply (recovery_iff_scalarGram _ hk i).mpr
    intro a b
    have he : scalarGram (twoCopies I) i a b = if a = b then (2 : ℂ)⁻¹ else 0 := by
      change ((twoCopies I a)ᴴ * twoCopies I b) i i = _
      simp [twoCopies_gram]
    rw [he,twoCopies_gram]
  refine ⟨hk, hr, recovery_perfect hr hs, ?_⟩
  rintro ⟨V,hv,he⟩
  have P : V * Vᴴ = (2 : ℂ)⁻¹ • (1 : Matrix (I × Bool) (I × Bool) ℂ) := by
    simpa using (he 1).symm.trans twoCopies_identity
  have e : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc V Vᴴ, hv, Matrix.mul_one]
  rw [P, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul] at e
  have bad := congrArg (fun X : Matrix (I × Bool) (I × Bool) ℂ => X (i,true) (i,true)) e
  norm_num at bad

end
end RecognitionPhysics.Derivation.Quantum.UnitaryStep
