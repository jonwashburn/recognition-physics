import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointFlowPerturbation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.Ascoli

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointProductLimit
open Filter NativeSelfAdjointFlowGroup NativeSelfAdjointFlowGenerator
open NativeSelfAdjointFlowContinuity NativeSelfAdjointFlowPerturbation
open NativePhotonCoupledOperator NativeBoundedHamiltonianFlow NativeSelfAdjointFlowDomain
open scoped Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def coupledStep (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) : E →L[ℂ] E :=
  (unitaryFlow (boundedPerturb A V)
    (boundedPerturb_isSelfAdjoint A hA V
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)) t).toLinearIsometry.toContinuousLinearMap

def splitStep (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) : E →L[ℂ] E :=
  (unitaryFlow A hA (t/2)).toLinearIsometry.toContinuousLinearMap *
    coupledStep A hA (V+V) (hV.add hV) (t/2)

def stepDefect (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) : E →L[ℂ] E :=
  (t⁻¹ : ℂ) • (splitStep A hA V hV t-coupledStep A hA V hV t)

def splitEvolution (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) (n : ℕ) : E →L[ℂ] E :=
  splitStep A hA V hV (t/((n : ℝ)+1)) ^ (n+1)

def StrongProductLimit (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) : Prop :=
  ∀ (t : ℝ) (x : E), Tendsto (fun n => splitEvolution A hA V hV t n x)
    atTop (𝓝 (coupledStep A hA V hV t x))

theorem splitStep_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) (x : E) :
    ‖splitStep A hA V hV t x‖=‖x‖ := by
  change ‖unitaryFlow A hA (t/2) (unitaryFlow _ _ (t/2) x)‖=‖x‖
  rw [(unitaryFlow A hA (t/2)).norm_map,(unitaryFlow _ _ (t/2)).norm_map]

theorem splitStep_zero (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) : splitStep A hA V hV 0=1 := by
  ext x
  change unitaryFlow A hA (0/2) (unitaryFlow _ _ (0/2) x)=x
  simp only [zero_div,unitaryFlow_zero]

theorem coupledStep_zero (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) : coupledStep A hA V hV 0=1 := by
  ext x
  exact unitaryFlow_zero _ _ x

theorem splitStep_error_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) (x : E) :
    ‖splitStep A hA V hV t x-coupledStep A hA V hV t x‖ ≤
      |t| * (2*‖V‖)*‖x‖ := by
  have hb := boundedPerturb_flow_bound A hA (V+V)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hV.add hV)) x (t/2)
  have hc := boundedPerturb_flow_bound A hA V
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV) x t
  have he := norm_sub_le_norm_sub_add_norm_sub (splitStep A hA V hV t x)
    (unitaryFlow A hA t x) (coupledStep A hA V hV t x)
  have hd : ‖splitStep A hA V hV t x-unitaryFlow A hA t x‖ ≤ |t| * ‖V‖*‖x‖ := by
    change ‖unitaryFlow A hA (t/2) (unitaryFlow _ _ (t/2) x)-unitaryFlow A hA t x‖ ≤ _
    have hu : unitaryFlow A hA t x=
        unitaryFlow A hA (t/2) (unitaryFlow A hA (t/2) x) := by
      rw [← unitaryFlow_add]
      congr 1
      ring
    rw [hu]
    rw [← map_sub,(unitaryFlow A hA (t/2)).norm_map]
    apply hb.trans
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ)<2)]
    have hn := norm_add_le V V
    calc
      _ ≤ (|t| / 2)*(‖V‖+‖V‖)*‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hn (by positivity)) (norm_nonneg x)
      _ = |t| * ‖V‖*‖x‖ := by ring
  have hh : ‖unitaryFlow A hA t x-coupledStep A hA V hV t x‖ ≤ |t| * ‖V‖*‖x‖ := by
    rw [norm_sub_rev]
    exact hc
  exact he.trans (by nlinarith [hd,hh])

theorem stepDefect_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) (x : E) :
    ‖stepDefect A hA V hV t x‖ ≤ (2*‖V‖)*‖x‖ := by
  by_cases ht : t=0
  · simp [stepDefect,ht]
    positivity
  · simp only [stepDefect,ContinuousLinearMap.smul_apply,ContinuousLinearMap.sub_apply,
      norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ |t|⁻¹*(|t| * (2*‖V‖)*‖x‖) :=
        mul_le_mul_of_nonneg_left (splitStep_error_bound A hA V hV t x) (by positivity)
      _ = (2*‖V‖)*‖x‖ := by
        simp only [← mul_assoc,inv_mul_cancel₀ (abs_ne_zero.mpr ht),one_mul]

theorem moving_flow_tendsto (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} {z : ι → E} {y : E}
    (hr : Tendsto r l (𝓝 0)) (hz : Tendsto z l (𝓝 y)) :
    Tendsto (fun i => unitaryFlow A hA (r i) (z i)) l (𝓝 y) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hy := (unitaryFlow_continuous A hA y).continuousAt.tendsto.comp hr
  simp only [unitaryFlow_zero] at hy
  filter_upwards [Metric.tendsto_nhds.mp hz (ε/2) (by positivity),
    Metric.tendsto_nhds.mp hy (ε/2) (by positivity)] with i hi hj
  have h := dist_triangle (unitaryFlow A hA (r i) (z i))
    (unitaryFlow A hA (r i) y) y
  rw [(unitaryFlow A hA (r i)).isometry.dist_eq] at h
  dsimp only [Function.comp_def] at hj
  linarith

theorem stepDefect_tendsto_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (x : A.domain) :
    Tendsto (fun t => stepDefect A hA V hV t (x : E)) (𝓝 0) (𝓝 0) := by
  let C := boundedPerturb A V
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)
  let B := boundedPerturb A (V+V)
  have hB : IsSelfAdjoint B := boundedPerturb_isSelfAdjoint A hA (V+V)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hV.add hV))
  have halfDeriv : HasDerivAt (fun t : ℝ => t/2) (1/2) 0 :=
    (hasDerivAt_id 0).div_const 2
  have had := (unitaryFlow_derivative A hA (0/2) x).scomp 0 halfDeriv
  have hbd := (unitaryFlow_derivative B hB (0/2) x).scomp 0 halfDeriv
  simp only [zero_div,Function.comp_def,unitaryFlow_zero] at had hbd
  have ha := had.tendsto_slope_zero
  have hc := (unitaryFlow_derivative C hC 0 x).tendsto_slope_zero
  have hv := hbd.tendsto_slope_zero
  simp only [zero_add,zero_div,unitaryFlow_zero] at ha hc hv
  have hr : Tendsto (fun t : ℝ => t/2) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_div,id_eq] using
      ((tendsto_id : Tendsto (id : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))).div_const
        (2 : ℝ)).mono_left nhdsWithin_le_nhds
  have hm := moving_flow_tendsto A hA hr hv
  have hsum := (ha.sub hc).add hm
  have he : (1/2 : ℝ) • (Complex.I • A x)-Complex.I • C x+
      (1/2 : ℝ) • (Complex.I • B x)=0 := by
    simp only [C,B,boundedPerturb_apply,ContinuousLinearMap.add_apply,smul_add,
      ← Complex.coe_smul,smul_smul]
    module
  rw [he] at hsum
  have hp : Tendsto (fun t => stepDefect A hA V hV t (x : E)) (𝓝[≠] 0) (𝓝 0) := by
    convert hsum using 1
    funext t
    change (t : ℂ)⁻¹ • (unitaryFlow A hA (t/2) (unitaryFlow B hB (t/2) (x : E))-
        unitaryFlow C hC t (x : E)) =
      t⁻¹ • (unitaryFlow A hA (t/2) (x : E)-(x : E))-
        t⁻¹ • (unitaryFlow C hC t (x : E)-(x : E))+
          unitaryFlow A hA (t/2) (t⁻¹ • (unitaryFlow B hB (t/2) (x : E)-(x : E)))
    simp only [← Complex.coe_smul,Complex.ofReal_inv,smul_sub,map_smul,map_sub]
    abel
  have hz : stepDefect A hA V hV 0 (x : E)=0 := by simp [stepDefect]
  rw [← hz] at hp
  simpa only [hz] using (continuousAt_iff_punctured_nhds.mpr hp).tendsto

theorem bounded_dense_tendsto (F : ℝ → E →L[ℂ] E) (D : Set E) (hD : Dense D)
    (M : ℝ) (hM : 0 ≤ M) (hF : ∀ t x, ‖F t x‖ ≤ M*‖x‖)
    (hpoint : ∀ x ∈ D, Tendsto (fun t => F t x) (𝓝 0) (𝓝 0)) (x : E) :
    Tendsto (fun t => F t x) (𝓝 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨y,hy,hxy⟩ := hD.exists_dist_lt x (by positivity : 0 < ε/(2*(M+1)))
  filter_upwards [Metric.tendsto_nhds.mp (hpoint y hy) (ε/2) (by positivity)] with t ht
  rw [dist_zero_right] at ht ⊢
  have h := norm_add_le (F t (x-y)) (F t y)
  rw [map_sub,sub_add_cancel] at h
  have hb : ‖F t x-F t y‖ ≤ M*dist x y := by
    simpa only [map_sub,dist_eq_norm] using hF t (x-y)
  have hs := (mul_lt_mul_of_pos_right hxy (by positivity : 0 < 2*(M+1)))
  rw [div_mul_cancel₀ _ (by positivity : 2*(M+1) ≠ 0)] at hs
  nlinarith [show 0 ≤ dist x y from dist_nonneg]

theorem stepDefect_tendsto (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (x : E) :
    Tendsto (fun t => stepDefect A hA V hV t x) (𝓝 0) (𝓝 0) := by
  exact bounded_dense_tendsto _ A.domain hA.dense_domain (2*‖V‖) (by positivity)
    (stepDefect_bound A hA V hV) (fun x hx => stepDefect_tendsto_domain A hA V hV ⟨x,hx⟩) x

theorem bounded_linear_compact_uniform (F : ℝ → E →L[ℂ] E)
    (M : ℝ) (hM : 0 ≤ M) (hF : ∀ r x, ‖F r x‖ ≤ M*‖x‖)
    (hpoint : ∀ x, Tendsto (fun r => F r x) (𝓝 0) (𝓝 0))
    (K : Set E) (hK : IsCompact K) :
    TendstoUniformlyOn (fun r x => F r x) (fun _ => 0) (𝓝 0) K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hl (r : ℝ) : LipschitzWith ⟨M,hM⟩ (fun x : K => F r x) := by
    have hb : ‖F r‖ ≤ M := (F r).opNorm_le_bound hM (hF r)
    have h := (ContinuousLinearMap.lipschitzWith_of_opNorm_le (K := ⟨M,hM⟩) hb).comp
      (isometry_subtype_coe (s := K)).lipschitz
    simpa only [mul_one,Function.comp_def] using h
  have he := (LipschitzWith.uniformEquicontinuous _ ⟨M,hM⟩ hl).equicontinuous
  have ht := (he.tendsto_uniformFun_iff_pi (𝓝 0) (fun _ : K => (0 : E))).mpr
    (tendsto_pi_nhds.mpr fun x => hpoint (x : E))
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact UniformFun.tendsto_iff_tendstoUniformly.mp ht

theorem stepDefect_compact_uniform (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (K : Set E) (hK : IsCompact K) :
    TendstoUniformlyOn (fun r x => stepDefect A hA V hV r x)
      (fun _ => 0) (𝓝 0) K :=
  bounded_linear_compact_uniform _ (2*‖V‖) (by positivity)
    (stepDefect_bound A hA V hV) (stepDefect_tendsto A hA V hV) K hK

theorem contraction_iterate_error (S T : E →L[ℂ] E)
    (hS : ∀ x, ‖S x‖ ≤ ‖x‖) (x : E) (n : ℕ) (δ : ℝ)
    (hlocal : ∀ j < n, ‖(S-T) ((T^j) x)‖ ≤ δ) :
    ‖(S^n) x-(T^n) x‖ ≤ (n : ℝ)*δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := ih (fun j hj => hlocal j (Nat.lt_succ_of_lt hj))
    have hn := hlocal n (Nat.lt_succ_self n)
    have he : (S^(n+1)) x-(T^(n+1)) x =
        S ((S^n) x-(T^n) x)+(S-T) ((T^n) x) := by
      simp only [pow_succ',ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.sub_apply,map_sub]
      abel
    rw [he]
    have hb := (norm_add_le _ _).trans
      (add_le_add (hS ((S^n) x-(T^n) x)) hn)
    exact hb.trans (by push_cast; nlinarith [hi])

theorem coupledStep_power (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) (n : ℕ) :
    coupledStep A hA V hV t ^ n=coupledStep A hA V hV ((n : ℝ)*t) := by
  induction n with
  | zero => simp [coupledStep_zero]
  | succ n ih =>
    ext x
    rw [pow_succ',ContinuousLinearMap.mul_apply,ih]
    change unitaryFlow _ _ t (unitaryFlow _ _ ((n : ℝ)*t) x)=
      unitaryFlow _ _ (((n+1 : ℕ) : ℝ)*t) x
    rw [← unitaryFlow_add]
    have he : t+(n : ℝ)*t=((n+1 : ℕ) : ℝ)*t := by push_cast; ring
    rw [he]

theorem stepDefect_recover (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) :
    (t : ℂ) • stepDefect A hA V hV t=splitStep A hA V hV t-coupledStep A hA V hV t := by
  by_cases ht : t=0
  · simp [ht,splitStep_zero,coupledStep_zero]
  · simp only [stepDefect,smul_smul,Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht),one_smul]

theorem splitStep_mem_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) (x : A.domain) :
    splitStep A hA V hV t (x : E) ∈ A.domain := by
  have hb := unitaryFlow_mem_domain (boundedPerturb A (V+V))
    (boundedPerturb_isSelfAdjoint A hA (V+V)
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hV.add hV))) (t/2) x
  exact unitaryFlow_mem_domain A hA (t/2) ⟨_,hb⟩

theorem split_power_mem_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) (n : ℕ) (x : A.domain) :
    (splitStep A hA V hV t ^ n) (x : E) ∈ A.domain := by
  induction n with
  | zero => simpa using x.property
  | succ n ih =>
    rw [pow_succ',ContinuousLinearMap.mul_apply]
    exact splitStep_mem_domain A hA V hV t ⟨_,ih⟩

theorem splitEvolution_norm (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) (n : ℕ) (x : E) :
    ‖splitEvolution A hA V hV t n x‖=‖x‖ := by
  have hp (m : ℕ) : ‖(splitStep A hA V hV (t/((n : ℝ)+1)) ^ m) x‖=‖x‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply,splitStep_norm,ih]
  exact hp (n+1)

theorem strong_product_limit (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) : StrongProductLimit A hA V hV := by
  intro t x
  let C := boundedPerturb A V
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)
  let K : Set E := (fun r => unitaryFlow C hC r x) '' Set.Icc (-|t|) |t|
  have hK : IsCompact K := isCompact_Icc.image (unitaryFlow_continuous C hC x)
  have hu := stepDefect_compact_uniform A hA V hV K hK
  have ht : Tendsto (fun n : ℕ => t/((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(2*(|t|+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [ht.eventually (Metric.tendstoUniformlyOn_iff.mp hu δ hδ)] with n hn
  have hnpos : 0 < (n : ℝ)+1 := by positivity
  have hlocal (j : ℕ) (hj : j < n+1) :
      ‖(splitStep A hA V hV (t/((n : ℝ)+1))-
        coupledStep A hA V hV (t/((n : ℝ)+1)))
          ((coupledStep A hA V hV (t/((n : ℝ)+1)) ^ j) x)‖ ≤
        |t/((n : ℝ)+1)| * δ := by
    have hcast : (j : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast Nat.le_of_lt hj
    have hb : |(j : ℝ)*(t/((n : ℝ)+1))| ≤ |t| := by
      rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg j),abs_of_pos hnpos]
      calc
        _ ≤ ((n : ℝ)+1)*(|t|/((n : ℝ)+1)) :=
          mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = |t| := by field_simp
    have hy : (coupledStep A hA V hV (t/((n : ℝ)+1)) ^ j) x ∈ K := by
      rw [coupledStep_power]
      exact ⟨(j : ℝ)*(t/((n : ℝ)+1)),abs_le.mp hb,rfl⟩
    have hs := (hn _ hy).le
    rw [dist_zero_left] at hs
    have he := congrArg (fun F : E →L[ℂ] E =>
      F ((coupledStep A hA V hV (t/((n : ℝ)+1)) ^ j) x))
      (stepDefect_recover A hA V hV (t/((n : ℝ)+1)))
    simp only [ContinuousLinearMap.smul_apply] at he
    rw [← he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hs (abs_nonneg _)
  have he := contraction_iterate_error
    (splitStep A hA V hV (t/((n : ℝ)+1)))
    (coupledStep A hA V hV (t/((n : ℝ)+1)))
    (fun y => (splitStep_norm A hA V hV _ y).le) x (n+1)
    (|t/((n : ℝ)+1)| * δ) hlocal
  have htime : ((n+1 : ℕ) : ℝ)*(t/((n : ℝ)+1))=t := by push_cast; field_simp
  rw [coupledStep_power,htime] at he
  have hscale : ((n+1 : ℕ) : ℝ)*(|t/((n : ℝ)+1)| * δ)=|t| * δ := by
    rw [abs_div,abs_of_pos hnpos]
    push_cast
    field_simp
  rw [hscale] at he
  rw [dist_eq_norm]
  apply he.trans_lt
  dsimp [δ]
  have hd : 0 < 2*(|t|+1) := by positivity
  rw [← mul_div_assoc,div_lt_iff₀ hd]
  nlinarith [abs_nonneg t]

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointProductLimit
