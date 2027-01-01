import RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointProductLimit

noncomputable section
namespace RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointBoundedTrotter
open Filter NativeSelfAdjointFlowGroup NativeSelfAdjointFlowGenerator
open NativeSelfAdjointFlowContinuity NativeSelfAdjointFlowPerturbation
open NativePhotonCoupledOperator NativeBoundedHamiltonianFlow
open NativeSelfAdjointProductLimit
open scoped Topology
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def splitStep (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) : E →L[ℂ] E :=
  (unitaryFlow A hA t).toLinearIsometry.toContinuousLinearMap * evolution V t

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
  change ‖unitaryFlow A hA t (unitaryEvolution V hV t x)‖=‖x‖
  rw [(unitaryFlow A hA t).norm_map, (unitaryEvolution V hV t).norm_map]

theorem splitStep_zero (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) : splitStep A hA V hV 0=1 := by
  ext x
  change unitaryFlow A hA 0 (unitaryEvolution V hV 0 x)=x
  rw [unitaryEvolution_zero, unitaryFlow_zero]

theorem bounded_orbit_bound (V : E →L[ℂ] E) (hV : IsSelfAdjoint V)
    (t : ℝ) (x : E) : ‖unitaryEvolution V hV t x-x‖ ≤ |t| *‖V‖*‖x‖ := by
  have hb (s : ℝ) : ‖Complex.I • V (unitaryEvolution V hV s x)‖ ≤ ‖V‖*‖x‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
    simpa only [(unitaryEvolution V hV s).norm_map] using
      V.le_opNorm (unitaryEvolution V hV s x)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => (orbit_derivative V hV s x).hasDerivWithinAt)
    (fun s (_ : s ∈ (Set.univ : Set ℝ)) => hb s)
    (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  simpa only [unitaryEvolution_zero, sub_zero, Real.norm_eq_abs,
    mul_comm, mul_left_comm, mul_assoc] using he

theorem splitStep_error_bound (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) (x : E) :
    ‖splitStep A hA V hV t x-coupledStep A hA V hV t x‖ ≤
      |t| * (2*‖V‖)*‖x‖ := by
  have hc := boundedPerturb_flow_bound A hA V
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV) x t
  have hd : ‖splitStep A hA V hV t x-unitaryFlow A hA t x‖ ≤ |t| *‖V‖*‖x‖ := by
    change ‖unitaryFlow A hA t (unitaryEvolution V hV t x)-unitaryFlow A hA t x‖ ≤ _
    rw [← map_sub, (unitaryFlow A hA t).norm_map]
    exact bounded_orbit_bound V hV t x
  have he := norm_sub_le_norm_sub_add_norm_sub (splitStep A hA V hV t x)
    (unitaryFlow A hA t x) (coupledStep A hA V hV t x)
  have hh : ‖unitaryFlow A hA t x-coupledStep A hA V hV t x‖ ≤ |t| *‖V‖*‖x‖ := by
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

theorem stepDefect_tendsto_domain (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (x : A.domain) :
    Tendsto (fun t => stepDefect A hA V hV t (x : E)) (𝓝 0) (𝓝 0) := by
  let C := boundedPerturb A V
  have hC : IsSelfAdjoint C := boundedPerturb_isSelfAdjoint A hA V
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hV)
  have ha := (unitaryFlow_derivative A hA 0 x).tendsto_slope_zero
  have hc := (unitaryFlow_derivative C hC 0 x).tendsto_slope_zero
  have hv := (orbit_derivative V hV 0 (x : E)).tendsto_slope_zero
  simp only [zero_add, unitaryFlow_zero, unitaryEvolution_zero] at ha hc hv
  have hr : Tendsto (fun t : ℝ => t) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hm := moving_flow_tendsto A hA hr hv
  have hsum := (ha.sub hc).add hm
  have he : Complex.I • A x-Complex.I • C x+Complex.I • V (x : E)=0 := by
    simp only [C, boundedPerturb_apply, smul_add]
    abel
  rw [he] at hsum
  have hp : Tendsto (fun t => stepDefect A hA V hV t (x : E)) (𝓝[≠] 0) (𝓝 0) := by
    convert hsum using 1
    funext t
    change (t : ℂ)⁻¹ • (unitaryFlow A hA t (unitaryEvolution V hV t (x : E))-
        unitaryFlow C hC t (x : E)) =
      t⁻¹ • (unitaryFlow A hA t (x : E)-(x : E))-
        t⁻¹ • (unitaryFlow C hC t (x : E)-(x : E))+
          unitaryFlow A hA t (t⁻¹ • (unitaryEvolution V hV t (x : E)-(x : E)))
    simp only [← Complex.coe_smul,Complex.ofReal_inv,smul_sub,map_smul,map_sub]
    abel
  have hz : stepDefect A hA V hV 0 (x : E)=0 := by simp [stepDefect]
  rw [← hz] at hp
  simpa only [hz] using (continuousAt_iff_punctured_nhds.mpr hp).tendsto

theorem stepDefect_tendsto (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (x : E) :
    Tendsto (fun t => stepDefect A hA V hV t x) (𝓝 0) (𝓝 0) := by
  exact bounded_dense_tendsto _ A.domain hA.dense_domain (2*‖V‖) (by positivity)
    (stepDefect_bound A hA V hV) (fun x hx => stepDefect_tendsto_domain A hA V hV ⟨x,hx⟩) x

theorem stepDefect_compact_uniform (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (K : Set E) (hK : IsCompact K) :
    TendstoUniformlyOn (fun r x => stepDefect A hA V hV r x)
      (fun _ => 0) (𝓝 0) K :=
  bounded_linear_compact_uniform _ (2*‖V‖) (by positivity)
    (stepDefect_bound A hA V hV) (stepDefect_tendsto A hA V hV) K hK

theorem stepDefect_recover (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (t : ℝ) :
    (t : ℂ) • stepDefect A hA V hV t=splitStep A hA V hV t-coupledStep A hA V hV t := by
  by_cases ht : t=0
  · simp [ht,splitStep_zero,coupledStep_zero]
  · simp only [stepDefect,smul_smul,Complex.ofReal_inv,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht),one_smul]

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

end RecognitionPhysics.Derivation.Foundation.NativeSelfAdjointBoundedTrotter
