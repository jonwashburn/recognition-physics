import Mathlib

namespace RecognitionPhysics.Masses.JointPositiveTransferGroup
noncomputable section
open scoped Topology ComplexConjugate
open Filter

def weight (t : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (Complex.I * (t : ℂ) * (Real.log ‖z‖ : ℂ))

@[simp] theorem weight_norm (t : ℝ) (z : ℂ) : ‖weight t z‖ = ‖z‖ := by
  simp [weight, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

@[simp] theorem weight_zero_time (z : ℂ) : weight 0 z = z := by simp [weight]
@[simp] theorem weight_zero (t : ℝ) : weight t 0 = 0 := by simp [weight]

theorem weight_mul (s t : ℝ) (z : ℂ) :
    weight s z * weight t z = weight (s+t) z * z := by
  simp only [weight, Complex.ofReal_add]
  rw [show Complex.I*((s:ℂ)+t)*(Real.log ‖z‖:ℂ) =
    Complex.I*(s:ℂ)*(Real.log ‖z‖:ℂ)+Complex.I*t*(Real.log ‖z‖:ℂ) by ring,
    Complex.exp_add]
  ring

theorem weight_star_mul (t : ℝ) (z : ℂ) :
    star (weight t z) * weight t z = star z * z := by
  apply Complex.ext
  · simpa only [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
      weight_norm] using congrArg (fun x : ℝ => x^2) (weight_norm t z)
  · simp [Complex.star_def, Complex.mul_im]
    ring

theorem weight_continuous : Continuous (fun p : ℝ × ℂ => weight p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.2=0
  · change Tendsto (fun q : ℝ × ℂ => weight q.1 q.2) (𝓝 p) (𝓝 (weight p.1 p.2))
    rw [hp,weight_zero]
    apply squeeze_zero_norm (fun q : ℝ × ℂ => le_of_eq (weight_norm q.1 q.2))
    simpa only [ContinuousAt,hp,norm_zero] using (continuous_snd.norm.continuousAt :
      Tendsto (fun q : ℝ × ℂ => ‖q.2‖) (𝓝 p) (𝓝 ‖p.2‖))
  · unfold weight
    fun_prop (disch := exact norm_ne_zero_iff.mpr hp)

theorem weight_continuous_space (t : ℝ) : Continuous (weight t) :=
  weight_continuous.comp (continuous_const.prodMk continuous_id)

section Operators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E

def weighted (T : Op) (t : ℝ) : Op := cfc (weight t) T

theorem weighted_zero (T : Op) (hT : IsStarNormal T) : weighted T 0 = T := by
  unfold weighted
  have h : weight 0 = (fun z : ℂ => z) := funext weight_zero_time
  rw [h,cfc_id' ℂ T hT]

theorem weighted_mul (T : Op) (hT : IsStarNormal T) (s t : ℝ) :
    weighted T s * weighted T t = weighted T (s+t) * T := by
  rw [weighted,weighted,← cfc_mul _ _ T (weight_continuous_space s).continuousOn
    (weight_continuous_space t).continuousOn]
  simp only [weight_mul]
  rw [cfc_mul (weight (s+t)) (fun z : ℂ => z) T (weight_continuous_space (s+t)).continuousOn continuousOn_id,
    cfc_id' ℂ T hT]
  rfl

theorem weighted_star_mul (T : Op) (hT : IsStarNormal T) (t : ℝ) :
    star (weighted T t) * weighted T t = star T * T := by
  rw [weighted,← cfc_star,← cfc_mul _ _ T
    (weight_continuous_space t).star.continuousOn (weight_continuous_space t).continuousOn]
  simp only [weight_star_mul]
  rw [cfc_mul (star : ℂ → ℂ) (fun z : ℂ => z) T continuous_star.continuousOn continuousOn_id,cfc_star_id (a := T) (ha := hT),cfc_id' ℂ T hT]

theorem weighted_norm (T : Op) (hT : IsStarNormal T) (t : ℝ) (x : E) :
    ‖weighted T t x‖=‖T x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right,
    ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right]
  change (inner ℂ x ((star (weighted T t)*weighted T t) x)).re =
    (inner ℂ x ((star T*T) x)).re
  rw [weighted_star_mul T hT]

def flow (T : Op) (t : ℝ) : Op :=
  (weighted T t).toLinearMap.extendOfNorm T.toLinearMap

theorem flow_transfer (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (t : ℝ) (x : E) : flow T t (T x)=weighted T t x := by
  apply LinearMap.extendOfNorm_eq hd
  exact ⟨1,fun y => by simpa only [one_mul] using (weighted_norm T hT t y).le⟩

theorem flow_norm_le (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (t : ℝ) (x : E) : ‖flow T t x‖ ≤ ‖x‖ := by
  simpa only [one_mul] using LinearMap.norm_extendOfNorm_apply_le
    (f := (weighted T t).toLinearMap) (e := T.toLinearMap) hd 1
    (fun y => by simpa only [one_mul] using (weighted_norm T hT t y).le) x

theorem flow_zero (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (x : E) : flow T 0 x=x := by
  refine hd.induction_on (p := fun x => flow T 0 x=x) x
    (isClosed_eq (flow T 0).continuous continuous_id) ?_
  intro y
  rw [flow_transfer T hT hd,weighted_zero T hT]

theorem weighted_commutes (T : Op) (hT : IsStarNormal T) (t : ℝ) :
    weighted T t * T = T * weighted T t := by
  simpa only [weighted,cfc_id ℂ T hT] using
    (cfc_commute_cfc (weight t) (id : ℂ → ℂ) T).eq

theorem flow_commutes_transfer (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (t : ℝ) : flow T t * T = T * flow T t := by
  ext x
  refine hd.induction_on (p := fun x => (flow T t*T) x=(T*flow T t) x) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  simp only [ContinuousLinearMap.mul_apply,flow_transfer T hT hd]
  exact congrArg (fun A : Op => A y) (weighted_commutes T hT t)

theorem flow_mul_transfer (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (t : ℝ) : flow T t * T = weighted T t := by
  ext x
  exact flow_transfer T hT hd t x

theorem eq_of_mul_transfer (T : Op) (hd : DenseRange T) (A B : Op)
    (h : A*T=B*T) : A=B := by
  ext x
  refine hd.induction_on (p := fun x => A x=B x) x
    (isClosed_eq A.continuous B.continuous) ?_
  intro y
  exact congrArg (fun L : Op => L y) h

theorem flow_add (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (s t : ℝ) : flow T (s+t)=flow T s * flow T t := by
  apply eq_of_mul_transfer T hd
  apply eq_of_mul_transfer T hd
  calc
    (flow T (s+t)*T)*T = weighted T (s+t)*T := by rw [flow_mul_transfer T hT hd]
    _ = weighted T s * weighted T t := (weighted_mul T hT s t).symm
    _ = (flow T s*T)*(flow T t*T) := by rw [flow_mul_transfer T hT hd,flow_mul_transfer T hT hd]
    _ = (flow T s*flow T t*T)*T := by
      rw [mul_assoc,← mul_assoc T (flow T t) T,← flow_commutes_transfer T hT hd]
      simp only [mul_assoc]

theorem flow_norm (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (t : ℝ) (x : E) : ‖flow T t x‖=‖x‖ := by
  refine hd.induction_on (p := fun x => ‖flow T t x‖=‖x‖) x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [flow_transfer T hT hd,weighted_norm T hT]

def group (T : Op) (hT : IsStarNormal T) (hd : DenseRange T) (t : ℝ) : E ≃ₗᵢ[ℂ] E where
  toFun := flow T t
  invFun := flow T (-t)
  left_inv x := by
    change (flow T (-t)*flow T t) x=x
    rw [← flow_add T hT hd,neg_add_cancel,flow_zero T hT hd]
  right_inv x := by
    change (flow T t*flow T (-t)) x=x
    rw [← flow_add T hT hd,add_neg_cancel,flow_zero T hT hd]
  map_add' := (flow T t).map_add
  map_smul' := (flow T t).map_smul
  norm_map' := flow_norm T hT hd t

theorem weighted_continuous (T : Op) (hT : IsStarNormal T) : Continuous (weighted T) := by
  let f (t : ℝ) : C(spectrum ℂ T,ℂ) :=
    ⟨fun z => weight t z, (weight_continuous_space t).comp continuous_subtype_val⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact weight_continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hh := (cfcHom_continuous hT).comp hf
  have he : weighted T = fun t => cfcHom hT (f t) := by
    funext t
    exact cfc_apply (weight t) T (hf := (weight_continuous_space t).continuousOn) (ha := hT)
  rw [he]
  exact hh

theorem flow_continuous (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (x : E) : Continuous (fun t => flow T t x) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro e he
  obtain ⟨y,hy⟩ := hd.exists_dist_lt x (by positivity : 0<e/3)
  have hc : Continuous (fun s => weighted T s y) := (weighted_continuous T hT).clm_apply continuous_const
  obtain ⟨d,hdpos,hdt⟩ := (Metric.continuousAt_iff.mp hc.continuousAt) (e/3) (by positivity)
  refine ⟨d,hdpos,fun s hs => ?_⟩
  have hm := hdt hs
  have h1 : dist (flow T s x) (flow T s (T y))=dist x (T y) := by
    simp only [dist_eq_norm,← map_sub,flow_norm T hT hd]
  have h2 : dist (flow T t (T y)) (flow T t x)=dist x (T y) := by
    rw [dist_comm]
    simp only [dist_eq_norm,← map_sub,flow_norm T hT hd]
  have htri := dist_triangle (flow T s x) (flow T s (T y)) (flow T t x)
  have htri2 := dist_triangle (flow T s (T y)) (flow T t (T y)) (flow T t x)
  rw [h1,flow_transfer T hT hd] at htri
  rw [h2,flow_transfer T hT hd,flow_transfer T hT hd] at htri2
  linarith

theorem flow_dist (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (t : ℝ) (x y : E) : dist (flow T t x) (flow T t y)=dist x y := by
  simp only [dist_eq_norm,← map_sub,flow_norm T hT hd]

theorem flow_unique (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (U : ℝ → Op) (hU : ∀ t x, U t (T x)=weighted T t x) : U=flow T := by
  funext t
  apply eq_of_mul_transfer T hd
  ext x
  simp only [ContinuousLinearMap.mul_apply,hU,flow_transfer T hT hd]

theorem denseRange_of_selfAdjoint_injective (T : Op) (hT : IsSelfAdjoint T)
    (hi : Function.Injective T) : DenseRange T := by
  have hk : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have ha : T.adjoint=T := by simpa only [ContinuousLinearMap.star_eq_adjoint] using hT.star_eq
  have hh := ContinuousLinearMap.orthogonal_ker T
  rw [hk,Submodule.bot_orthogonal_eq_top,ha] at hh
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hh.symm

theorem square_injective (K : Op) (hK : Function.Injective K) :
    Function.Injective (star K*K) := by
  intro a b hab
  let x := a-b
  have hx : (star K*K) x=0 := by simp only [x,map_sub,hab,sub_self]
  have hn := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_right K x
  change ‖K x‖^2=(inner ℂ x ((star K*K) x)).re at hn
  rw [hx,inner_zero_right,Complex.zero_re] at hn
  have hz : K x=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  apply hK
  exact sub_eq_zero.mp (by simpa only [x,map_sub] using hz)

theorem square_denseRange (K : Op) (hK : Function.Injective K) :
    DenseRange (star K*K) :=
  denseRange_of_selfAdjoint_injective _ (IsSelfAdjoint.star_mul_self K) (square_injective K hK)

theorem flow_commutes_cfc (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (t : ℝ) (f : ℂ → ℂ) : flow T t * cfc f T = cfc f T * flow T t := by
  apply eq_of_mul_transfer T hd
  have h1 : cfc f T*T=T*cfc f T := by
    simpa only [cfc_id ℂ T hT] using (cfc_commute_cfc f (id : ℂ → ℂ) T).eq
  calc
    (flow T t*cfc f T)*T = (flow T t*T)*cfc f T := by rw [mul_assoc,h1,← mul_assoc]
    _ = weighted T t*cfc f T := by rw [flow_mul_transfer T hT hd]
    _ = cfc f T*weighted T t := (cfc_commute_cfc (weight t) f T).eq
    _ = (cfc f T*flow T t)*T := by rw [mul_assoc,flow_mul_transfer T hT hd]

theorem spectral_pairing_conserved (T : Op) (hT : IsStarNormal T) (hd : DenseRange T)
    (t : ℝ) (f : ℂ → ℂ) (x : E) :
    inner ℂ (flow T t x) (cfc f T (flow T t x))=inner ℂ x (cfc f T x) := by
  have hc := congrArg (fun L : Op => L x) (flow_commutes_cfc T hT hd t f)
  change flow T t (cfc f T x)=cfc f T (flow T t x) at hc
  rw [← hc]
  exact (group T hT hd t).inner_map_map x (cfc f T x)

end Operators
end
end RecognitionPhysics.Masses.JointPositiveTransferGroup
