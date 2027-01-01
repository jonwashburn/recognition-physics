import RecognitionPhysics.Derivation.Foundation.NativePhotonCenteredTransversality
import RecognitionPhysics.Derivation.Foundation.NativePhotonSpacetimeCovariance
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

namespace RecognitionPhysics.Derivation.Foundation.NativePhotonPolarizationLimit

open NativePhotonDispersion NativePhotonCausalLimit NativePhotonSpacetimeCovariance
open NativePhotonFreeField NativePhotonCenteredTransversality
open NormedSpace
open scoped BigOperators InnerProductSpace

noncomputable section

theorem sine_cubic_error (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have hpos : ∀ x : ℝ, 0 < x → |Real.sin x - x| ≤ x ^ 3 / 6 := by
    intro x hx
    obtain ⟨y, _, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
      (f := Real.sin) (n := 2) hx Real.contDiff_sin.contDiffOn
    have hp : taylorWithinEval Real.sin 2 (Set.Icc 0 x) 0 x = x := by
      norm_num [taylorWithinEval_succ,
        Real.iteratedDerivWithin_sin_Icc _ hx (Set.left_mem_Icc.mpr hx.le),
        show (2 : ℕ) = 1 + 1 from rfl]
    rw [hp] at he
    rw [he, abs_div, abs_mul, abs_pow, sub_zero, abs_of_nonneg hx.le]
    norm_num
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (by positivity : 0 ≤ x ^ 3)
        (Real.abs_cos_le_one y)) (by norm_num)
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h := hpos (-x) (neg_pos.mpr hx)
    rw [Real.sin_neg, neg_sub_neg, abs_sub_comm] at h
    simpa only [abs_of_neg hx] using h
  · subst x; norm_num
  · simpa only [abs_of_pos hx] using hpos x hx

def scaledSineMomentum (a : ℝ) (p : Momentum) : Momentum :=
  fun j => (2 / a) * Real.sin (a * p j / 2)

theorem scaledSineMomentum_error_coord {a : ℝ} (ha : 0 < a) (p : Momentum) (j : Fin 3) :
    |scaledSineMomentum a p j - p j| ≤ a ^ 2 * |p j| ^ 3 / 24 := by
  have he := sine_cubic_error (a * p j / 2)
  calc
    _ = (2 / a) * |Real.sin (a * p j / 2) - a * p j / 2| := by
      rw [← abs_of_pos (show 0 < 2 / a by positivity), ← abs_mul]
      congr 1
      unfold scaledSineMomentum
      field_simp
    _ ≤ (2 / a) * (|a * p j / 2| ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      rw [abs_div, abs_mul, abs_of_pos ha]
      norm_num
      field_simp
      ring

theorem sum_labels {A : Type*} [AddCommMonoid A] (g : (Fin 1 → Fin 3) → A) :
    ∑ q, g q = ∑ j : Fin 3, g (fun _ => j) := by
  let e : (Fin 1 → Fin 3) ≃ Fin 3 :=
    { toFun := fun q => q 0
      invFun := fun j _ => j
      left_inv := fun q => by funext i; exact congrArg q (Fin.eq_zero i).symm
      right_inv := fun _ => rfl }
  exact (Equiv.sum_comp e.symm g).symm

def momentumVector (p : Momentum) : Polarization 1 :=
  WithLp.toLp 2 (fun q => (p (q 0) : ℂ))

theorem momentumVector_norm (p : Momentum) : ‖momentumVector p‖ = radius p := by
  have hs : ‖momentumVector p‖ ^ 2 = radius p ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, sum_labels, radius_sq]
    simp [momentumVector, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (momentumVector p), radius_nonneg p]

theorem momentumVector_sub (p q : Momentum) :
    momentumVector p - momentumVector q = momentumVector (fun j => p j - q j) := by
  ext i
  simp [momentumVector]

theorem scaledSineMomentum_vector_error {a : ℝ} (ha : 0 < a) (p : Momentum) :
    ‖momentumVector (scaledSineMomentum a p) - momentumVector p‖ ≤
      a ^ 2 * radius p ^ 3 / 24 := by
  have hc (j : Fin 3) : |scaledSineMomentum a p j - p j| ≤
      (a ^ 2 * radius p ^ 2 / 24) * |p j| := by
    have hsq : |p j| ^ 2 ≤ radius p ^ 2 := by
      gcongr
      exact coord_abs_le_radius p j
    calc
      _ ≤ a ^ 2 * |p j| ^ 3 / 24 := scaledSineMomentum_error_coord ha p j
      _ = (a ^ 2 / 24) * |p j| ^ 2 * |p j| := by ring
      _ ≤ (a ^ 2 / 24) * radius p ^ 2 * |p j| := by gcongr
      _ = _ := by ring
  have hs : ‖momentumVector (scaledSineMomentum a p) - momentumVector p‖ ^ 2 ≤
      (a ^ 2 * radius p ^ 3 / 24) ^ 2 := by
    rw [momentumVector_sub, momentumVector_norm, radius_sq]
    calc
      _ ≤ ∑ j, ((a ^ 2 * radius p ^ 2 / 24) * |p j|) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hc j) 2
      _ = (a ^ 2 * radius p ^ 2 / 24) ^ 2 * radius p ^ 2 := by
        simp_rw [mul_pow, sq_abs, ← Finset.mul_sum]
        rw [← radius_sq]
      _ = _ := by ring
  have hn := radius_nonneg p
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs

theorem norm_normalize_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ‖normalize x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [norm_normalize hx]

theorem normalize_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (hy : y ≠ 0) :
    ‖normalize x - normalize y‖ ≤ 2 * ‖x - y‖ / ‖y‖ := by
  have hi : ‖y‖ • (normalize x - normalize y) =
      (‖y‖ - ‖x‖) • normalize x + (x - y) := by
    rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]
    abel
  apply (le_div_iff₀ (norm_pos_iff.mpr hy)).mpr
  calc
    _ = ‖‖y‖ • (normalize x - normalize y)‖ := by rw [norm_smul, Real.norm_eq_abs, abs_norm]; ring
    _ = ‖(‖y‖ - ‖x‖) • normalize x + (x - y)‖ := by rw [hi]
    _ ≤ ‖(‖y‖ - ‖x‖) • normalize x‖ + ‖x - y‖ := norm_add_le _ _
    _ ≤ |‖y‖ - ‖x‖| * 1 + ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      gcongr
      exact norm_normalize_le_one x
    _ ≤ ‖x - y‖ + ‖x - y‖ := by
      rw [mul_one, abs_sub_comm]
      gcongr
      exact abs_norm_sub_norm_le x y
    _ = _ := by ring

def transverseProjector (p : Momentum) : Polarization 1 →L[ℂ] Polarization 1 :=
  (Submodule.span ℂ {momentumVector p})ᗮ.starProjection

theorem transverseProjector_apply (p : Momentum) (v : Polarization 1) :
    transverseProjector p v = v -
      (inner ℂ (momentumVector p) v / (‖momentumVector p‖ ^ 2 : ℝ)) • momentumVector p := by
  rw [transverseProjector, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, RCLike.ofReal_eq_complex_ofReal]

theorem span_normalize (x : Polarization 1) :
    Submodule.span ℂ {normalize x} = Submodule.span ℂ {x} := by
  apply le_antisymm
  · exact Submodule.span_singleton_smul_le ℂ ‖x‖⁻¹ x
  · rw [Submodule.span_singleton_le_iff_mem]
    simpa only [norm_smul_normalize] using
      (Submodule.span ℂ {normalize x}).smul_of_tower_mem ‖x‖
        (Submodule.mem_span_singleton_self _)

theorem transverseProjector_apply_normalized (p : Momentum) (v : Polarization 1) :
    transverseProjector p v =
      v - inner ℂ (normalize (momentumVector p)) v • normalize (momentumVector p) := by
  unfold transverseProjector
  simp only [← span_normalize (momentumVector p)]
  rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton]
  by_cases hp : momentumVector p = 0
  · simp [hp]
  · simp [norm_normalize hp]

theorem unit_rankOne_error (u w v : Polarization 1) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖(v - inner ℂ u v • u) - (v - inner ℂ w v • w)‖ ≤
      2 * ‖u - w‖ * ‖v‖ := by
  have hi : (v - inner ℂ u v • u) - (v - inner ℂ w v • w) =
      inner ℂ (w - u) v • u + inner ℂ w v • (w - u) := by
    rw [inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hi]
  calc
    _ ≤ ‖inner ℂ (w - u) v • u‖ + ‖inner ℂ w v • (w - u)‖ := norm_add_le _ _
    _ ≤ (‖w - u‖ * ‖v‖) * ‖u‖ + (‖w‖ * ‖v‖) * ‖w - u‖ := by
      simp only [norm_smul]
      gcongr <;> exact norm_inner_le_norm _ _
    _ ≤ (‖w - u‖ * ‖v‖) * 1 + (1 * ‖v‖) * ‖w - u‖ := by gcongr
    _ = _ := by rw [norm_sub_rev w u]; ring

theorem transverseProjector_error (p q : Momentum) (hq : momentumVector q ≠ 0)
    (v : Polarization 1) :
    ‖transverseProjector p v - transverseProjector q v‖ ≤
      (4 * ‖momentumVector p - momentumVector q‖ / radius q) * ‖v‖ := by
  rw [transverseProjector_apply_normalized, transverseProjector_apply_normalized]
  calc
    _ ≤ 2 * ‖normalize (momentumVector p) - normalize (momentumVector q)‖ * ‖v‖ :=
      unit_rankOne_error _ _ _ (norm_normalize_le_one _) (norm_normalize_le_one _)
    _ ≤ 2 * (2 * ‖momentumVector p - momentumVector q‖ / ‖momentumVector q‖) * ‖v‖ := by
      gcongr
      exact normalize_error _ _ hq
    _ = _ := by rw [momentumVector_norm]; ring

theorem native_polarization_error {a : ℝ} (ha : 0 < a) (p : Momentum) (v : Polarization 1) :
    ‖transverseProjector (scaledSineMomentum a p) v - transverseProjector p v‖ ≤
      (a ^ 2 * radius p ^ 2 / 6) * ‖v‖ := by
  by_cases hp : momentumVector p = 0
  · have hp0 : p = 0 := by
      funext j
      have hi := congrArg (fun z : Polarization 1 => z (fun _ => j)) hp
      simpa [momentumVector] using hi
    subst p
    have hs : scaledSineMomentum a 0 = 0 := by funext j; simp [scaledSineMomentum]
    simp [hs, radius]
  · have hr : 0 < radius p := by rw [← momentumVector_norm]; exact norm_pos_iff.mpr hp
    calc
      _ ≤ (4 * ‖momentumVector (scaledSineMomentum a p) - momentumVector p‖ /
          radius p) * ‖v‖ := transverseProjector_error _ _ hp v
      _ ≤ (4 * (a ^ 2 * radius p ^ 3 / 24) / radius p) * ‖v‖ := by
        gcongr
        exact scaledSineMomentum_vector_error ha p
      _ = _ := by field_simp; ring

theorem native_polarization_operator_error {a : ℝ} (ha : 0 < a) (p : Momentum) :
    ‖transverseProjector (scaledSineMomentum a p) - transverseProjector p‖ ≤
      a ^ 2 * radius p ^ 2 / 6 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  exact native_polarization_error ha p v

theorem momentumVector_inner (p : Momentum) (v : Polarization 1) :
    inner ℂ (momentumVector p) v = ∑ j : Fin 3, (p j : ℂ) * v (fun _ => j) := by
  rw [PiLp.inner_apply, sum_labels]
  apply Finset.sum_congr rfl
  intro j _
  simp [momentumVector, mul_comm]

theorem transverseProjector_divergence (k : Fin 1 → Momentum) (v : Polarization 1) :
    centeredDivergence k (transverseProjector (sineMomentum (k 0)) v) = 0 := by
  change (∑ j : Fin 3, (sineMomentum (k 0) j : ℂ) *
    transverseProjector (sineMomentum (k 0)) v (fun _ => j)) = 0
  rw [← momentumVector_inner]
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp
    ((Submodule.span ℂ {momentumVector (sineMomentum (k 0))})ᗮ.starProjection_apply_mem v)

theorem transverseProjector_eq_self_iff (k : Fin 1 → Momentum) (v : Polarization 1) :
    transverseProjector (sineMomentum (k 0)) v = v ↔ centeredDivergence k v = 0 := by
  rw [transverseProjector, Submodule.starProjection_eq_self_iff,
    Submodule.mem_orthogonal_singleton_iff_inner_right, momentumVector_inner]
  rfl

theorem original_divergence_of_centered_projector (k : Fin 1 → Momentum)
    (v : Polarization 1) (q : Fin 1 → Fin 3) :
    NativePhotonTransverseSector.divergenceValue 1 0 q k
      (centeredField k (transverseProjector (sineMomentum (k 0)) v)) = 0 := by
  rw [divergence_centered, transverseProjector_divergence, mul_zero]

theorem momentumVector_scaledSine (a : ℝ) (p : Momentum) :
    momentumVector (scaledSineMomentum a p) =
      (1 / a) • momentumVector (sineMomentum (fun j => a * p j)) := by
  ext q
  simp [momentumVector, scaledSineMomentum, sineMomentum, Complex.real_smul]
  ring

theorem transverseProjector_scaledSine {a : ℝ} (ha : 0 < a) (p : Momentum)
    (v : Polarization 1) :
    transverseProjector (scaledSineMomentum a p) v =
      transverseProjector (sineMomentum (fun j => a * p j)) v := by
  rw [transverseProjector_apply_normalized, transverseProjector_apply_normalized,
    momentumVector_scaledSine, normalize_smul_of_pos (show 0 < 1 / a by positivity)]

theorem original_divergence_of_scaled_projector {a : ℝ} (ha : 0 < a)
    (p : Momentum) (v : Polarization 1) (q : Fin 1 → Fin 3) :
    NativePhotonTransverseSector.divergenceValue 1 0 q (fun _ j => a * p j)
      (centeredField (fun _ j => a * p j)
        (transverseProjector (scaledSineMomentum a p) v)) = 0 := by
  rw [transverseProjector_scaledSine ha]
  exact original_divergence_of_centered_projector _ _ _

theorem centeredField_sub (k : Fin 1 → Momentum) (v w : Polarization 1) :
    centeredField k v - centeredField k w = centeredField k (v - w) := by
  ext q
  simp [centeredField, mul_sub]

theorem native_polarization_error_original {a : ℝ} (ha : 0 < a)
    (p : Momentum) (v : Polarization 1) :
    ‖centeredField (fun _ j => a * p j) (transverseProjector (scaledSineMomentum a p) v) -
      centeredField (fun _ j => a * p j) (transverseProjector p v)‖ ≤
      (a ^ 2 * radius p ^ 2 / 6) * ‖v‖ := by
  rw [centeredField_sub, centeredField_norm]
  exact native_polarization_error ha p v

theorem scaledSineMomentum_radius_lower {a : ℝ} (ha : 0 < a) (p : Momentum)
    (hband : a * radius p ≤ 1) :
    (23 / 24 : ℝ) * radius p ≤ radius (scaledSineMomentum a p) := by
  have hr := radius_nonneg p
  have hsq : a ^ 2 * radius p ^ 2 ≤ 1 := by
    have hs := pow_le_pow_left₀ (mul_nonneg ha.le hr) hband 2
    simpa only [mul_pow, one_pow] using hs
  have he : ‖momentumVector (scaledSineMomentum a p) - momentumVector p‖ ≤ radius p / 24 := by
    calc
      _ ≤ a ^ 2 * radius p ^ 3 / 24 := scaledSineMomentum_vector_error ha p
      _ = (a ^ 2 * radius p ^ 2) * radius p / 24 := by ring
      _ ≤ 1 * radius p / 24 := by gcongr
      _ = _ := by ring
  have ht := norm_sub_norm_le (momentumVector p) (momentumVector (scaledSineMomentum a p))
  rw [norm_sub_rev, momentumVector_norm, momentumVector_norm] at ht
  linarith

end
end RecognitionPhysics.Derivation.Foundation.NativePhotonPolarizationLimit
